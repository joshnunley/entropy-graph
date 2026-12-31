import Bundles
import Sizes

/-! Share replacement for codes. The shares of a coordinate sum to its
value. One share of every bundle is fixed by the others. -/
noncomputable section
open Finset Module
namespace EntGraph.Lift
variable {α F A : Type} [DecidableEq α] [Field F] [AddCommGroup A] [Module F A]
variable (l : Lift α)

/-- Sums over the bundles. -/
def bundleSum (F : Type) [Field F] [Module F A] : (l.old → A) →ₗ[F] (l.M → A) :=
  LinearMap.pi fun i => ∑ p : l.old with p.1.1 = (i:α), LinearMap.proj p

theorem bundleSum_apply (z : l.old → A) (i : l.M) :
    l.bundleSum F z i = ∑ p : l.old with p.1.1 = (i:α), z p := by
  simp [bundleSum]

abbrev Free (F : Type) [Field F] [Module F A] := LinearMap.ker (l.bundleSum (A:=A) F)

variable {l}

theorem Clean.first (a : l.Clean) : ∃ f : α → α × Finset α, ∀ i ∈ l.M, f i ∈ l.old ∧ (f i).1 = i := by
  classical
  refine ⟨fun i => if h : i ∈ l.M then (a.demand i h).choose else (i,∅),fun i h => ?_⟩
  simp only [h,dif_pos]
  exact (a.demand i h).choose_spec

theorem bundleSum_surjective (a : l.Clean) : Function.Surjective (l.bundleSum (A:=A) F) := by
  obtain ⟨f,hf⟩ := a.first
  intro y
  refine ⟨fun p => if p.1 = f p.1.1 then read y p.1.1 else 0,funext fun i => ?_⟩
  obtain ⟨h1,h2⟩ := hf i i.2
  rw [bundleSum_apply,sum_eq_single ⟨f i,h1⟩]
  · simp [h2,read_mem y i.2]
  · intro p hp ne
    have e := (mem_filter.mp hp).2
    rw [if_neg]
    rw [e]
    exact fun h => ne (Subtype.ext h)
  intro h
  exact (h (mem_filter.mpr ⟨mem_univ _,h2⟩)).elim

theorem free_dim [FiniteDimensional F A] (a : l.Clean) :
    finrank F (l.Free (A:=A) F) + l.M.card * finrank F A = l.old.card * finrank F A := by
  have := (l.bundleSum (A:=A) F).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (bundleSum_surjective a),finrank_top] at this
  simp only [finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at this
  change finrank F (LinearMap.ker (l.bundleSum (A:=A) F)) + _ = _
  omega

open scoped Classical in
/-- Mains keep their value. A share is a free letter, corrected at the first request. -/
def shareCode (F : Type) [Field F] [Module F A] (l : Lift α) (f : α → α × Finset α) {S : Type}
    (c : α → S → A) (v : α) (x : S × l.Free (A:=A) F) : A :=
  if v ∈ l.M then c v x.1 else
    if h : ∃ p : l.old, l.label p = v then
      x.2.1 h.choose + if h.choose.1 = f h.choose.1.1 then c h.choose.1.1 x.1 else 0
    else 0

variable {S : Type} {c : α → S → A} {f : α → α × Finset α}

theorem shareCode_main {i : α} (h : i ∈ l.M) (x : S × l.Free (A:=A) F) :
    shareCode F l f c i x = c i x.1 := by simp [shareCode,h]

theorem shareCode_share (a : l.Clean) {p : α × Finset α} (h : p ∈ l.old)
    (x : S × l.Free (A:=A) F) : shareCode F l f c (l.label p) x =
      x.2.1 ⟨p,h⟩ + if p = f p.1 then c p.1 x.1 else 0 := by
  have n : l.label p ∉ l.M := disjoint_left.mp a.fresh
    (fill (a.ground p h).1 (member h))
  have e : ∃ q : l.old, l.label q = l.label p := ⟨⟨p,h⟩,rfl⟩
  have u : e.choose = ⟨p,h⟩ := Subtype.ext (a.inject e.choose.2 h e.choose_spec)
  unfold shareCode
  rw [if_neg n,dif_pos e,u]

theorem shareCode_sum (a : l.Clean) (hf : ∀ i ∈ l.M, f i ∈ l.old ∧ (f i).1 = i) {i : α}
    (h : i ∈ l.M) (x : S × l.Free (A:=A) F) :
    ∑ p : l.old with p.1.1 = i, shareCode F l f c (l.label p) x = c i x.1 := by
  obtain ⟨h1,h2⟩ := hf i h
  have z : ∑ p : l.old with p.1.1 = i, x.2.1 p = 0 := by
    rw [← bundleSum_apply (F:=F) l x.2.1 ⟨i,h⟩]
    exact congrFun x.2.2 ⟨i,h⟩
  simp_rw [shareCode_share a (Subtype.coe_prop _),sum_add_distrib]
  rw [z,zero_add,sum_eq_single ⟨f i,h1⟩]
  · simp [h2]
  · intro p hp ne
    have e := (mem_filter.mp hp).2
    rw [if_neg]
    rw [e]
    exact fun h => ne (Subtype.ext h)
  intro h
  exact (h (mem_filter.mpr ⟨mem_univ _,h2⟩)).elim

theorem shareCode_obeys (a : l.Clean) (hf : ∀ i ∈ l.M, f i ∈ l.old ∧ (f i).1 = i)
    (o : Obeys l.old c) : Obeys l.jobs (shareCode F l f c) := by
  intro q hq x y h
  rcases mem_union.mp hq with hq | hq
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    change shareCode F l f c i x = shareCode F l f c i y
    rw [shareCode_main hi,shareCode_main hi,← shareCode_sum (F:=F) (c:=c) a hf hi x,
      ← shareCode_sum (F:=F) (c:=c) a hf hi y]
    refine sum_congr rfl fun p hp => ?_
    have e := (mem_filter.mp hp).2
    refine h _ ?_
    rw [← e]
    exact member p.2
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨g1,g2⟩ := a.ground p hp
  have k : c p.1 x.1 = c p.1 y.1 := by
    refine o p hp _ _ fun b hb => ?_
    have := h b (mem_union_right _ hb)
    rwa [shareCode_main (g2 hb),shareCode_main (g2 hb)] at this
  rw [← shareCode_sum (F:=F) (c:=c) a hf g1 x,← shareCode_sum (F:=F) (c:=c) a hf g1 y] at k
  have m : (⟨p,hp⟩ : l.old) ∈ univ.filter fun r : l.old => r.1.1 = p.1 :=
    mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [← add_sum_erase _ _ m,← add_sum_erase _ _ m] at k
  have rest : ∑ r ∈ (univ.filter fun r : l.old => r.1.1 = p.1).erase ⟨p,hp⟩,
      shareCode F l f c (l.label r) x = ∑ r ∈ (univ.filter fun r : l.old => r.1.1 = p.1).erase ⟨p,hp⟩,
      shareCode F l f c (l.label r) y := by
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨r1,r2⟩ := mem_erase.mp hr
    refine h _ (mem_union_left _ (mem_erase.mpr ⟨fun e => r1 (Subtype.ext (a.inject r.2 hp e)),?_⟩))
    have e := (mem_filter.mp r2).2
    rw [← e]
    exact member r.2
  rw [rest] at k
  exact add_right_cancel k

theorem shareCode_sep (a : l.Clean) (sep : ∀ s x, Agree c l.M s x → s = x)
    {x y : S × l.Free (A:=A) F} (h : Agree (shareCode F l f c) l.vertices x y) : x = y := by
  have s : x.1 = y.1 := sep _ _ fun b hb => by
    have := h b (mem_union_right _ hb)
    rwa [shareCode_main hb,shareCode_main hb] at this
  refine Prod.ext s (Subtype.ext (funext fun p => ?_))
  have := h (l.label p) (mem_union_left _ (fill (a.ground p p.2).1 (member p.2)))
  rw [shareCode_share a p.2,shareCode_share a p.2,s] at this
  exact add_right_cancel this

end EntGraph.Lift
#print axioms EntGraph.Lift.free_dim
#print axioms EntGraph.Lift.shareCode_obeys
#print axioms EntGraph.Lift.shareCode_sep
