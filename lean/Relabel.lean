import DualSpace
import Bundles

/-! A storage problem with one request per coordinate is a graph on
0, ..., n-1. All storage values are kept. -/
noncomputable section
open Finset Module
namespace EntGraph

open scoped Classical in
/-- Extend a code from the vertices by a constant. -/
def spread {α W B : Type} (f : W → α) (z : B) (c : W → B) (a : α) : B :=
  if h : ∃ v, f v = a then c h.choose else z

theorem spread_val {α W B : Type} {f : W → α} (inj : Function.Injective f) (z : B) (c : W → B) (v : W) :
    spread f z c (f v) = c v := by
  have h : ∃ u, f u = f v := ⟨v,rfl⟩
  rw [spread,dif_pos h]
  exact congrArg c (inj h.choose_spec)

section relabel
variable {α W : Type} [Fintype W] [DecidableEq W]

/-- G is the graph of the requests J on the names of M. -/
structure Names (f : W → α) (G : W → Finset W) (M : Finset α) (J : Jobs α) : Prop where
  inj : Function.Injective f
  onto : ∀ a, a ∈ M ↔ ∃ v, f v = a
  jobs : ∀ q, q ∈ J ↔ ∃ v, q.1 = f v ∧ ∀ a, a ∈ q.2 ↔ ∃ u ∈ G v, f u = a

variable {f : W → α} {G : W → Finset W} {M : Finset α} {J : Jobs α}

omit [Fintype W] [DecidableEq W] in
theorem Names.ground (n : Names f G M J) : Ground M J := by
  constructor
  intro q hq
  obtain ⟨v,e,h⟩ := (n.jobs q).mp hq
  refine ⟨(n.onto _).mpr ⟨v,e.symm⟩,fun a ha => ?_⟩
  obtain ⟨u,_,e⟩ := (h a).mp ha
  exact (n.onto _).mpr ⟨u,e⟩

theorem Names.pull (n : Names f G M J) {S A : Type} {c : α → S → A} (o : Obeys J c) :
    Obeys (arcs G) (fun v => c (f v)) := by
  classical
  refine obeys_arcs.mpr fun v s x h => ?_
  refine o (f v,(G v).image f) ((n.jobs _).mpr ⟨v,rfl,fun a => mem_image⟩) s x ?_
  intro b hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
  exact h u hu

theorem Names.push (n : Names f G M J) {S A : Type} {c : α → S → A}
    (o : Obeys (arcs G) (fun v => c (f v))) : Obeys J c := by
  rintro ⟨a,B⟩ hq s x h
  obtain ⟨v,rfl,e⟩ := (n.jobs _).mp hq
  exact obeys_arcs.mp o v s x fun u hu => h _ ((e _).mpr ⟨u,hu,rfl⟩)

theorem Names.setSizes (n : Names f G M J) :
    EntGraph.setSizes univ (arcs G) = EntGraph.setSizes M J := by
  ext r
  constructor
  · intro h
    obtain ⟨t,C,pos,ne,o,rfl⟩ := set_arcs h
    have _ := ne.to_subtype
    let c : α → C → Bits t := spread f (fun _ => 0) fun v x => x.1 v
    have cv (v : W) : c (f v) = fun x : C => x.1 v := spread_val n.inj _ _ v
    have k := setSizes_code n.ground (c:=c) (n.push (by
      simp only [cv]
      exact obeys_arcs.mpr fun v s x h => o v s s.2 x x.2 h)) pos (by simp [Bits])
    rwa [words_inj (by
      intro x y h
      refine Subtype.ext (funext fun v => ?_)
      have := word_eq.mp h (f v) ((n.onto _).mpr ⟨v,rfl⟩)
      rwa [cv] at this),Fintype.card_coe] at k
  rintro ⟨t,C,pos,ne,o,rfl⟩
  have _ := ne.to_subtype
  have k := setSizes_code arcs_ground (n.pull o) pos (by simp [Bits])
  rwa [words_inj (by
    intro x y h
    refine Subtype.ext (funext fun a => ?_)
    obtain ⟨v,e⟩ := (n.onto _).mp a.2
    have := word_eq.mp h v (mem_univ v)
    simp only [e,read_mem _ a.2] at this
    exact this),Fintype.card_coe] at k

theorem Names.spaceSizes (n : Names f G M J) (F : Type) [Field F] :
    EntGraph.spaceSizes F univ (arcs G) = EntGraph.spaceSizes F M J := by
  classical
  ext r
  constructor
  · rintro ⟨t,C,pos,o,rfl⟩
    let b : W → C →ₗ[F] (Fin t → F) := fun v =>
      (LinearMap.proj (R:=F) (φ:=fun _ : ↥(univ : Finset W) => Fin t → F) ⟨v,mem_univ v⟩).comp
        C.subtype
    let c := spread f 0 b
    have cv (v : W) : c (f v) = b v := spread_val n.inj _ _ v
    have o' : Obeys J (fun a => (c a : C → Fin t → F)) := n.push (by
      simp only [cv]
      refine obeys_arcs.mpr fun v s x h => ?_
      have := obeys_arcs.mp o v s x fun u hu => by
        simp only [read_mem _ (mem_univ _)]
        exact h u hu
      simp only [read_mem _ (mem_univ _)] at this
      exact this)
    have k := spaceSizes_code n.ground o' pos (by simp)
    have ker : kernel c M = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => Subtype.ext (funext fun v => ?_)
      have := mem_kernel.mp hx (f v) ((n.onto _).mpr ⟨v,rfl⟩)
      rw [cv] at this
      exact this
    rwa [dimOn,ker,finrank_bot,Nat.sub_zero] at k
  rintro ⟨t,C,pos,o,rfl⟩
  have mem (v : W) : f v ∈ M := (n.onto _).mpr ⟨v,rfl⟩
  let c : W → C →ₗ[F] (Fin t → F) := fun v =>
    (LinearMap.proj (R:=F) (φ:=fun _ : M => Fin t → F) ⟨f v,mem v⟩).comp C.subtype
  have o' := n.pull o
  have e : (fun v (x : C) => read x.1 (f v)) = fun v => (c v : C → Fin t → F) := by
    funext v x
    exact read_mem _ (mem v)
  rw [e] at o'
  have k := spaceSizes_code arcs_ground o' pos (by simp)
  have ker : kernel c univ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => Subtype.ext (funext fun a => ?_)
    obtain ⟨v,e⟩ := (n.onto _).mp a.2
    have := mem_kernel.mp hx v (mem_univ v)
    obtain ⟨a,ha⟩ := a
    subst e
    exact this
  rwa [dimOn,ker,finrank_bot,Nat.sub_zero] at k

theorem Names.fieldSizes (n : Names f G M J) :
    EntGraph.fieldSizes univ (arcs G) = EntGraph.fieldSizes M J := by
  unfold EntGraph.fieldSizes
  simp only [n.spaceSizes]

variable [DecidableEq α]

/-- Ranks along a map of the coordinates. -/
def Rank.along (h : Rank α) (f : W → α) : Rank W where
  val A := h (A.image f)
  zero := by rw [image_empty,h.zero]
  mono := fun _ _ e => h.mono (image_subset_image e)
  sub A B := by
    rw [image_union]
    exact (add_le_add le_rfl (h.mono (image_inter_subset f A B))).trans (h.sub _ _)
  unit i := by rw [image_singleton]; exact h.unit _

def Rank.back (h : Rank W) (inj : Function.Injective f) : Rank α where
  val A := h (univ.filter fun v => f v ∈ A)
  zero := by simp [h.zero]
  mono := fun _ _ e => h.mono (monotone_filter_right _ fun _ _ w => e w)
  sub A B := by
    have a : (univ.filter fun v => f v ∈ A ∪ B) =
        (univ.filter fun v => f v ∈ A) ∪ univ.filter fun v => f v ∈ B := by ext; simp
    have b : (univ.filter fun v => f v ∈ A ∩ B) =
        (univ.filter fun v => f v ∈ A) ∩ univ.filter fun v => f v ∈ B := by ext; simp
    rw [a,b]
    exact h.sub _ _
  unit i := by
    by_cases e : ∃ v, f v = i
    · obtain ⟨v,rfl⟩ := e
      rw [show (univ.filter fun u => f u ∈ ({f v} : Finset α)) = {v} by
        ext u; simp [inj.eq_iff]]
      exact h.unit v
    rw [show (univ.filter fun u => f u ∈ ({i} : Finset α)) = ∅ by
      ext u
      simpa using fun w => e ⟨u,w⟩,h.zero]
    exact zero_le_one

theorem Names.rankSizes (n : Names f G M J) :
    EntGraph.rankSizes univ (arcs G) = EntGraph.rankSizes M J := by
  ext r
  constructor
  · rintro ⟨h,v,rfl⟩
    refine ⟨h.back n.inj,?_,?_⟩
    · rintro ⟨a,B⟩ hq
      obtain ⟨u,rfl,e⟩ := (n.jobs _).mp hq
      have w := v (u,G u) (mem_image_of_mem _ (mem_univ u))
      have eB : (univ.filter fun v => f v ∈ B) = G u := by
        ext x
        rw [mem_filter,e]
        exact ⟨fun ⟨_,y,hy,k⟩ => n.inj k ▸ hy,fun k => ⟨mem_univ _,x,k,rfl⟩⟩
      have eA : (univ.filter fun v => f v ∈ {f u} ∪ B) = {u} ∪ G u := by
        rw [← eB]
        ext x
        simp [n.inj.eq_iff]
      change h (univ.filter _) - h (univ.filter _) = 0
      rw [eA,eB]
      exact w
    change _ = h (univ.filter _)
    congr 1
    ext x
    simpa using (n.onto (f x)).mpr ⟨x,rfl⟩
  rintro ⟨h,v,rfl⟩
  refine ⟨h.along f,?_,?_⟩
  · intro q hq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hq
    have w := v (f u,(G u).image f) ((n.jobs _).mpr ⟨u,rfl,fun a => mem_image⟩)
    change h (({u} ∪ G u).image f) - h ((G u).image f) = 0
    rw [image_union,image_singleton]
    exact w
  change _ = h (univ.image f)
  congr 1
  ext a
  simpa using n.onto a

end relabel

/-- The graph of a clean share replacement, on vertices 0, ..., n-1. -/
theorem Lift.Clean.names {α : Type} [DecidableEq α] {l : Lift α} (a : l.Clean) :
    ∃ (f : Fin l.vertices.card → α) (G : Fin l.vertices.card → Finset (Fin l.vertices.card)),
      Names f G l.vertices l.jobs ∧ ∀ v, v ∉ G v := by
  classical
  have ground : ∀ q ∈ l.jobs, q.1 ∈ l.vertices ∧ q.2 ⊆ l.vertices ∧ q.1 ∉ q.2 := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have s : l.T i ⊆ l.pool := fun x hx => fill hi hx
      exact ⟨mem_union_right _ hi,s.trans subset_union_left,
        fun x => disjoint_left.mp a.fresh (s x) hi⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨g1,g2⟩ := a.ground p hp
    have s : l.T p.1 ⊆ l.pool := fun x hx => fill g1 hx
    refine ⟨mem_union_left _ (s (member hp)),union_subset ((erase_subset _ _).trans
      (s.trans subset_union_left)) (g2.trans subset_union_right),?_⟩
    intro x
    rcases mem_union.mp x with x | x
    · exact notMem_erase _ _ x
    exact disjoint_left.mp a.fresh (s (member hp)) (g2 x)
  have ex : ∀ v ∈ l.vertices, ∃ B, (v,B) ∈ l.jobs := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨i,_,h⟩ := mem_biUnion.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hp).1)⟩
    exact ⟨_,mem_union_left _ (mem_image_of_mem _ h)⟩
  have uniq : ∀ v B D, (v,B) ∈ l.jobs → (v,D) ∈ l.jobs → B = D := by
    have cross : ∀ i ∈ l.M, ∀ p ∈ l.old, i ≠ l.label p := by
      rintro i hi p hp rfl
      exact disjoint_left.mp a.fresh (fill (a.ground p hp).1 (member hp)) hi
    intro v B D hB hD
    rcases mem_union.mp hB with h | h <;> rcases mem_union.mp hD with k | k
    · obtain ⟨i,hi,e⟩ := mem_image.mp h
      obtain ⟨j,hj,e'⟩ := mem_image.mp k
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
      rfl
    · obtain ⟨i,hi,e⟩ := mem_image.mp h
      obtain ⟨p,hp,e'⟩ := mem_image.mp k
      exact absurd ((Prod.mk.inj e).1.trans (Prod.mk.inj e').1.symm) (cross i hi p hp)
    · obtain ⟨p,hp,e⟩ := mem_image.mp h
      obtain ⟨i,hi,e'⟩ := mem_image.mp k
      exact absurd ((Prod.mk.inj e').1.trans (Prod.mk.inj e).1.symm) (cross i hi p hp)
    obtain ⟨p,hp,e⟩ := mem_image.mp h
    obtain ⟨q,hq,e'⟩ := mem_image.mp k
    obtain rfl := a.inject hp hq ((Prod.mk.inj e).1.trans (Prod.mk.inj e').1.symm)
    exact (Prod.mk.inj e).2.symm.trans (Prod.mk.inj e').2
  let e := l.vertices.equivFin.symm
  choose out ho using fun v : l.vertices => ex v v.2
  let G : Fin l.vertices.card → Finset (Fin l.vertices.card) := fun u =>
    univ.filter fun x => (e x).1 ∈ out (e u)
  have mem (u : Fin l.vertices.card) (b : α) : b ∈ out (e u) ↔ ∃ x ∈ G u, (e x).1 = b := by
    constructor
    · intro hb
      have hv := (ground _ (ho (e u))).2.1 hb
      refine ⟨e.symm ⟨b,hv⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;> rw [Equiv.apply_symm_apply]
      exact hb
    rintro ⟨x,hx,rfl⟩
    exact (mem_filter.mp hx).2
  refine ⟨fun x => (e x).1,G,⟨fun x y h => e.injective (Subtype.ext h),fun b => ?_,?_⟩,?_⟩
  · refine ⟨fun h => ⟨e.symm ⟨b,h⟩,by rw [Equiv.apply_symm_apply]⟩,?_⟩
    rintro ⟨x,rfl⟩
    exact (e x).2
  · rintro ⟨v,B⟩
    constructor
    · intro h
      have hv := (ground _ h).1
      refine ⟨e.symm ⟨v,hv⟩,by rw [Equiv.apply_symm_apply],fun b => ?_⟩
      rw [← mem,Equiv.apply_symm_apply,uniq v B _ h (ho ⟨v,hv⟩)]
    rintro ⟨x,h1,h2⟩
    simp only at h1 h2
    subst h1
    have : B = out (e x) := by
      ext b
      rw [h2,mem]
    rw [this]
    exact ho (e x)
  intro u hu
  exact (ground _ (ho (e u))).2.2 (mem_filter.mp hu).2

end EntGraph
#print axioms EntGraph.Names.setSizes
#print axioms EntGraph.Names.spaceSizes
#print axioms EntGraph.Names.rankSizes
#print axioms EntGraph.Lift.Clean.names
