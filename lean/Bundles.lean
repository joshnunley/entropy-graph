import Lift

/-! The rank of a set A after replacing receivers by share bundles is
  |shares in A| + h(mains in A together with completed bundles)
                 - |completed bundles|.
This identity also handles a bundle with just one share. -/
noncomputable section
open Finset
namespace EntGraph.Lift
variable {α : Type} [DecidableEq α] (l : Lift α)
def pool := l.M.biUnion l.T
def full (A : Finset α) := l.M.filter fun i => l.T i ⊆ A
def seen (A : Finset α) := (A ∩ l.M) ∪ l.full A
def value (h : Rank α) (A : Finset α) :=
  ((A ∩ l.pool).card:ℝ) + h (l.seen A) - (l.full A).card

structure Clean : Prop extends l.OnGround where
  fresh : Disjoint l.pool l.M

variable {l} {A B : Finset α} {x i j : α}
theorem full_in : i ∈ l.full A ↔ i ∈ l.M ∧ l.T i ⊆ A := mem_filter

theorem full_mono (e : A ⊆ B) : l.full A ⊆ l.full B :=
  fun _ a => full_in.mpr ⟨(full_in.mp a).1,(full_in.mp a).2.trans e⟩

theorem seen_mono (e : A ⊆ B) : l.seen A ⊆ l.seen B :=
  union_subset_union (inter_subset_inter e (Subset.refl _)) (full_mono e)

theorem fill (hi : i ∈ l.M) (v : x ∈ l.T i) : x ∈ l.pool :=
  mem_biUnion.mpr ⟨i,hi,v⟩

theorem Clean.unique (a : l.Clean) (p : x ∈ l.T i) (q : x ∈ l.T j) : i = j := by
  obtain ⟨r,rp,rfl⟩ := mem_image.mp p
  obtain ⟨s,sp,e⟩ := mem_image.mp q
  have eq := a.inject (mem_filter.mp sp).1 (mem_filter.mp rp).1 e
  subst s
  exact (mem_filter.mp rp).2.symm.trans (mem_filter.mp sp).2

theorem Clean.has (a : l.Clean) (hi : i ∈ l.M) : (l.T i).Nonempty := by
  obtain ⟨p,hp,rfl⟩ := a.demand i hi
  exact ⟨_,member hp⟩

theorem Clean.card (a : l.Clean) : l.pool.card = l.old.card := by
  refine (card_biUnion ?_).trans (count a.toOnGround)
  exact fun _ _ _ _ n => disjoint_left.mpr fun _ p q => n (a.unique p q)

theorem gain (h : Rank α) (A : Finset α) (x : α) :
    h (insert x A) ≤ h A + 1 := by
  have s := (h.cap {x} A).trans (h.unit x)
  rw [Rank.cond,singleton_union] at s
  linarith

theorem Clean.zero (a : l.Clean) (h : Rank α) : l.value h ∅ = 0 := by
  have e : l.full ∅ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i u
    obtain ⟨v,w⟩ := full_in.mp u
    obtain ⟨x,xp⟩ := a.has v
    exact notMem_empty _ (w xp)
  simp [value,seen,e,h.zero]

end EntGraph.Lift
#print axioms EntGraph.Lift.Clean.unique
#print axioms EntGraph.Lift.Clean.card
#print axioms EntGraph.Lift.Clean.zero
