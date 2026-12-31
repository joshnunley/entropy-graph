import Receivers
import Binning
import Subspace
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Fresh helpers for a list of capacities, for codes and for linear codes.
The new values depend only on the old coordinates of each capacity. -/
noncomputable section
open Finset Module
namespace EntGraph

open scoped Classical in
/-- The number of values on C among the states that agree with s on D. -/
def fibre {α S A : Type} [Fintype S] (c : α → S → A) (D C : Finset α) (s : S) : ℕ :=
  ((atom c D s).image (word C c)).card

theorem Even.fibre {α S A : Type} [Fintype S] [DecidableEq α] {c : α → S → A} {n : Finset α → ℕ}
    (e : Even c n) (C D : Finset α) (s : S) : EntGraph.fibre c D C s * n (C ∪ D) = n D :=
  e.values C D s

theorem fibre_pos {α S A : Type} [Fintype S] (c : α → S → A) (D C : Finset α) (s : S) :
    0 < fibre c D C s := by
  classical
  exact card_pos.mpr ⟨_,mem_image_of_mem _ (mem_atom.mpr (Agree.rfl' (s:=s)))⟩

/-- Replace the values on T. -/
def splice {α Y : Type} [DecidableEq α] (T : Finset α) (e c : α → Y) (a : α) : Y :=
  if a ∈ T then e a else c a

theorem install {α Y : Type} [DecidableEq α] (ob : (α → Y) → α × Finset α → Prop)
    (loc : ∀ c d q, c q.1 = d q.1 → (∀ b ∈ q.2, c b = d b) → ob c q → ob d q)
    {Z : Finset α} (c : α → Y) (ls : List (Load α))
    (apart : ls.Pairwise fun l r => Disjoint l.help r.help)
    (fresh : ∀ l ∈ ls, Disjoint l.help Z ∧ l.pay ∪ l.base ∪ l.side ⊆ Z)
    (step : ∀ l ∈ ls, ∃ e, ∀ q ∈ l.jobs, ob (splice l.help e c) q) :
    ∃ d, (∀ a ∈ Z, d a = c a) ∧ ∀ l ∈ ls, ∀ q ∈ l.jobs, ob d q := by
  induction ls with
  | nil => exact ⟨c,fun _ _ => rfl,by simp⟩
  | cons l ls ih =>
    obtain ⟨p1,p2⟩ := List.pairwise_cons.mp apart
    obtain ⟨d,hd,od⟩ := ih p2 (fun r hr => fresh r (by simp [hr])) fun r hr => step r (by simp [hr])
    obtain ⟨e,he⟩ := step l (by simp)
    obtain ⟨f1,f2⟩ := fresh l (by simp)
    refine ⟨splice l.help e d,fun a ha => ?_,List.forall_mem_cons.mpr ⟨fun q hq => ?_,?_⟩⟩
    · rw [splice,if_neg (disjoint_right.mp f1 ha),hd a ha]
    · have same (a : α) (ha : a ∈ l.pay ∪ l.base ∪ l.help ∪ l.side) :
          splice l.help e c a = splice l.help e d a := by
        unfold splice
        split
        · rfl
        refine (hd a (f2 ?_)).symm
        simp only [mem_union] at ha ⊢
        tauto
      obtain ⟨g1,g2⟩ := capacity_ground hq
      exact loc _ _ q (same _ (mem_union_left _ g1)) (fun b hb => same b (g2 hb)) (he q hq)
    intro r hr q hq
    obtain ⟨h1,h2⟩ := fresh r (by simp [hr])
    have same (a : α) (ha : a ∈ r.pay ∪ r.base ∪ r.help ∪ r.side) :
        d a = splice l.help e d a := by
      rw [splice,if_neg]
      intro k
      by_cases w : a ∈ r.help
      · exact disjoint_left.mp (p1 r hr) k w
      refine disjoint_left.mp f1 k (h2 ?_)
      simp only [mem_union] at ha ⊢
      tauto
    obtain ⟨g1,g2⟩ := capacity_ground hq
    exact loc _ _ q (same _ (mem_union_left _ g1)) (fun b hb => same b (g2 hb)) (od r hr q hq)

theorem splice_agree {α S A : Type} [DecidableEq α] {T C : Finset α} {e c : α → S → A} {s x : S}
    (d : Disjoint T C) : Agree (splice T e c) C s x ↔ Agree c C s x := by
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  rw [splice,if_neg (disjoint_right.mp d hb)]

/-- If the data take few values for each value of the side, helpers can index them. -/
theorem index_code {α S A : Type} [DecidableEq α] [Fintype S] [Fintype A] [Nonempty A]
    {c : α → S → A} {l : Load α} (free : Disjoint l.help (l.pay ∪ l.base ∪ l.side))
    (few : ∀ s, fibre c l.side (l.pay ∪ l.base) s ≤ Fintype.card A ^ l.help.card) :
    ∃ e, ∀ q ∈ l.jobs, ∀ s x, Agree (splice l.help e c) q.2 s x →
      splice l.help e c q.1 s = splice l.help e c q.1 x := by
  classical
  have ex (b : l.side → A) : ∃ j : ((l.pay ∪ l.base : Finset α) → A) → l.help → A,
      ∀ s x, word l.side c s = b → word l.side c x = b →
        j (word (l.pay ∪ l.base) c s) = j (word (l.pay ∪ l.base) c x) →
          word (l.pay ∪ l.base) c s = word (l.pay ∪ l.base) c x := by
    by_cases h : ∃ s, word l.side c s = b
    · obtain ⟨s,rfl⟩ := h
      let W := (atom c l.side s).image (word (l.pay ∪ l.base) c)
      have ne : Nonempty (W ↪ (l.help → A)) := by
        refine Function.Embedding.nonempty_of_card_le ?_
        rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe]
        refine le_trans (le_of_eq ?_) (few s)
        unfold fibre
        congr!
      obtain ⟨j⟩ := ne
      have mem (x : S) (h : word l.side c x = word l.side c s) : word (l.pay ∪ l.base) c x ∈ W :=
        mem_image_of_mem _ (mem_atom.mpr (word_eq.mp h.symm))
      refine ⟨fun v => if h : v ∈ W then j ⟨v,h⟩ else fun _ => Classical.arbitrary A,
        fun x y hx hy h => ?_⟩
      simp only [dif_pos (mem x hx),dif_pos (mem y hy)] at h
      exact congrArg Subtype.val (j.injective h)
    exact ⟨fun _ _ => Classical.arbitrary A,fun s _ hs => absurd ⟨s,hs⟩ h⟩
  choose j hj using ex
  let e : α → S → A := fun a s => if h : a ∈ l.help then
    j (word l.side c s) (word (l.pay ∪ l.base) c s) ⟨a,h⟩ else Classical.arbitrary A
  have d1 := (disjoint_union_right.mp free).1
  have d2 := (disjoint_union_right.mp free).2
  refine ⟨e,fun q hq s x h => ?_⟩
  rcases mem_union.mp hq with hq | hq
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have hi := (mem_sdiff.mp hi).1
    have := (splice_agree free).mp h
    obtain ⟨a1,a2⟩ := Agree.union.mp this
    simp only [splice,if_pos hi,e,dif_pos hi]
    rw [word_eq.mpr a1,word_eq.mpr a2]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
  obtain ⟨a1,a2⟩ := Agree.union.mp h
  have a2 := (splice_agree d2).mp a2
  have k : word (l.pay ∪ l.base) c s = word (l.pay ∪ l.base) c x := by
    refine hj (word l.side c x) s x (word_eq.mpr a2) rfl (funext fun a => ?_)
    have := a1 a a.2
    simp only [splice,if_pos a.2,e,dif_pos a.2] at this
    rwa [word_eq.mpr a2] at this
  have : i ∉ l.help := fun w => ni (mem_union_left _ w)
  simp only [splice,if_neg this]
  exact word_eq.mp k i hi

/-- Linear helpers exist when the conditional dimension is at most their room. -/
theorem index_space {α F S A : Type} [DecidableEq α] [Field F] [AddCommGroup S] [Module F S]
    [FiniteDimensional F S] [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    {c : α → S →ₗ[F] A} {l : Load α} (free : Disjoint l.help (l.pay ∪ l.base ∪ l.side))
    (few : finrank F (kernel c l.side) ≤
      finrank F (kernel c (l.pay ∪ l.base ∪ l.side)) + l.help.card * finrank F A) :
    ∃ e : α → S →ₗ[F] A, ∀ q ∈ l.jobs, ∀ x ∈ kernel (splice l.help e c) q.2,
      splice l.help e c q.1 x = 0 := by
  classical
  let K := kernel c l.side
  let K' := kernel c (l.pay ∪ l.base ∪ l.side)
  have sub : K' ≤ K := kernel_anti subset_union_right
  let Q := K.map K'.mkQ
  have dQ : finrank F Q ≤ finrank F (l.help → A) := by
    have e := (K'.mkQ.domRestrict K).finrank_range_add_finrank_ker
    have r : LinearMap.range (K'.mkQ.domRestrict K) = Q := by
      ext y
      simp [Q]
    have k : finrank F (LinearMap.ker (K'.mkQ.domRestrict K)) = finrank F K' := by
      have : LinearMap.ker (K'.mkQ.domRestrict K) = K'.comap K.subtype := by
        ext y
        simp
      rw [this]
      exact (Submodule.comapSubtypeEquivOfLe sub).finrank_eq
    rw [r,k] at e
    rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
    have few : finrank F K ≤ finrank F K' + l.help.card * finrank F A := few
    omega
  obtain ⟨j,hj⟩ := embed dQ
  obtain ⟨f,hf⟩ := j.exists_extend
  let e : α → S →ₗ[F] A := fun a => if h : a ∈ l.help then
    (LinearMap.proj (R:=F) (φ:=fun _ : l.help => A) ⟨a,h⟩).comp (f.comp K'.mkQ) else 0
  have d2 := (disjoint_union_right.mp free).2
  have old {C : Finset α} (d : Disjoint l.help C) : kernel (splice l.help e c) C = kernel c C := by
    ext x
    simp only [mem_kernel]
    refine forall_congr' fun b => forall_congr' fun hb => ?_
    rw [splice,if_neg (disjoint_right.mp d hb)]
  refine ⟨e,fun q hq x h => ?_⟩
  rcases mem_union.mp hq with hq | hq
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have hi := (mem_sdiff.mp hi).1
    rw [old free] at h
    have z : K'.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero K').mpr h
    simp only [splice,if_pos hi,e,dif_pos hi,LinearMap.comp_apply,z,map_zero]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
  rw [kernel_union,Submodule.mem_inf,old d2] at h
  obtain ⟨h1,h2⟩ := h
  have z : f (K'.mkQ x) = 0 := by
    funext a
    have := mem_kernel.mp h1 a a.2
    simp only [splice,if_pos a.2,e,dif_pos a.2] at this
    exact this
  have mem : K'.mkQ x ∈ Q := Submodule.mem_map_of_mem h2
  have z' : j ⟨K'.mkQ x,mem⟩ = 0 := by
    rw [← hf]
    exact z
  have : K'.mkQ x = 0 := congrArg Subtype.val (hj (z'.trans j.map_zero.symm))
  have := mem_kernel.mp ((Submodule.Quotient.mk_eq_zero K').mp this) i (mem_union_left _ hi)
  have ni : i ∉ l.help := fun w => ni (mem_union_left _ w)
  rwa [splice,if_neg ni]

end EntGraph
#print axioms EntGraph.install
#print axioms EntGraph.index_code
#print axioms EntGraph.index_space
