import Rank

/-! Expand joint recoveries into ordinary requests. The second
component gives known messages. Omit trivial requests for known data. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α] (h : Rank α)

abbrev Jobs (α : Type) := Finset (α × Finset α)
def Valid (L : Jobs α) := ∀ p ∈ L, h.Gets {p.1} p.2
def ask (A B : Finset α) : Jobs α := (A \ B).image fun i => (i,B)
def capacity (A H B : Finset α) := ask H (A ∪ B) ∪ ask A (H ∪ B)

variable {h}
theorem valid_union {L R : Jobs α} : Valid h (L ∪ R) ↔ Valid h L ∧ Valid h R := by
  simp only [Valid,mem_union,or_imp,forall_and]

theorem valid_ask {A B : Finset α} : Valid h (ask A B) ↔ h.Gets A B := by
  constructor
  · intro e
    have c (i : α) (hi : i ∈ A) : h.Gets {i} B := by
      by_cases s : i ∈ B
      · exact Rank.gets (singleton_subset_iff.mpr s)
      exact e (i,B) (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,s⟩,rfl⟩)
    clear e
    induction A using Finset.induction_on with
    | empty => exact Rank.gets (empty_subset _)
    | @insert a A _ ih =>
      rw [← singleton_union]
      exact (c a (mem_insert_self _ _)).pair (ih (fun i hi => c i (mem_insert_of_mem hi)))
  intro e p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact e.shrink (singleton_subset_iff.mpr (mem_sdiff.mp hi).1)

theorem valid_capacity {A H B : Finset α} :
    Valid h (capacity A H B) ↔ h.Gets H (A ∪ B) ∧ h.Gets A (H ∪ B) := by
  simp only [capacity,valid_union,valid_ask]

theorem width {A H B : Finset α} (v : Valid h (capacity A H B)) : h.cond A B ≤ H.card := by
  have a := (valid_capacity.mp v).2.price B
  rw [Rank.cond,Rank.cond,union_assoc,union_idempotent] at a
  exact le_trans a ((h.cap H B).trans (h.bound _))

theorem plain {A H : Finset α} (v : Valid h (capacity A H ∅)) : h A ≤ H.card := by
  simpa only [Rank.cond,h.zero,union_empty,sub_zero] using width v

theorem ask_size (A B : Finset α) : (ask A B).card ≤ A.card :=
  card_image_le.trans (card_le_card sdiff_subset)

theorem capacity_size (A H B : Finset α) : (capacity A H B).card ≤ H.card + A.card :=
  (card_union_le _ _).trans (Nat.add_le_add (ask_size _ _) (ask_size _ _))

end EntGraph
#print axioms EntGraph.valid_ask
#print axioms EntGraph.valid_capacity
#print axioms EntGraph.width
#print axioms EntGraph.capacity_size
