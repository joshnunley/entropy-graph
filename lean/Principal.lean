import Rank

/-! One unit principal extension along C. We use a fresh label e,
forgetting its old rank wherever it occurs. -/
noncomputable section
open Finset
namespace EntGraph.Rank
variable {α : Type} [DecidableEq α]
variable (h : Rank α) (C : Finset α)

def bump (A : Finset α) := min (h A + 1) (h (A ∪ C))

theorem low (A : Finset α) : h A ≤ h.bump C A :=
  le_min (by linarith) (h.mono subset_union_left)

theorem mixed (A B : Finset α) :
    h.bump C (A ∪ B) + h (A ∩ B) ≤ h.bump C A + h B := by
  unfold bump
  rw [← min_add_add_right (h A+1) (h (A ∪ C)) (h B)]
  apply le_min
  · refine (add_le_add (min_le_left _ _) le_rfl).trans ?_
    linarith [h.sub A B]
  refine (add_le_add (min_le_right _ _) le_rfl).trans ?_
  have t := h.sub (A ∪ C) B
  rw [union_right_comm] at t
  have s := h.mono (inter_subset_inter (show A ⊆ A ∪ C from subset_union_left) (Subset.refl B))
  linarith

theorem both (A B : Finset α) :
    h.bump C (A ∪ B)+h.bump C (A ∩ B) ≤ h.bump C A + h.bump C B := by
  have a : h.bump C (A ∪ B)+h.bump C (A ∩ B) ≤ h.bump C A + (h B+1) := by
    have b : h.bump C (A ∩ B) ≤ h (A ∩ B)+1 := min_le_left _ _
    linarith [h.mixed C A B]
  have b : h.bump C (A ∪ B)+h.bump C (A ∩ B) ≤ h A+1+h.bump C B := by
    have t := h.mixed C B A
    rw [union_comm B,inter_comm B] at t
    have u : h.bump C (A ∩ B) ≤ h (A ∩ B)+1 := min_le_left _ _
    linarith
  have c := h.sub (A ∪ C) (B ∪ C)
  rw [show A ∪ C ∪ (B ∪ C) = A ∪ B ∪ C by ext; simp; tauto,
    show (A ∪ C) ∩ (B ∪ C) = (A ∩ B) ∪ C by ext; simp; tauto] at c
  have d := (add_le_add (min_le_right (h (A ∪ B)+1) _) (min_le_right (h (A ∩ B)+1) _)).trans c
  unfold bump at a b ⊢
  rw [← min_add_add_left _ (h B+1) (h (B ∪ C))]
  apply le_min a
  rw [← min_add_add_right (h A+1) (h (A ∪ C)) (h (B ∪ C))]
  exact le_min (b.trans (add_le_add le_rfl (min_le_right _ _))) d

end EntGraph.Rank
#print axioms EntGraph.Rank.mixed
#print axioms EntGraph.Rank.both
