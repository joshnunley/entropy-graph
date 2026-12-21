import Bundles

noncomputable section
open Finset
namespace EntGraph.Lift
variable {α : Type} [DecidableEq α]

theorem discount (h : Rank α) (X : Finset α) {A B : Finset α} (w : A ⊆ B) :
    h (X ∪ B) - B.card ≤ h (X ∪ A) - A.card := by
  have q := (h.cap (B \ A) (X ∪ A)).trans (h.bound _)
  rw [Rank.cond,union_left_comm,sdiff_union_of_subset w,card_sdiff_of_subset w,
    Nat.cast_sub (card_le_card w)] at q
  linarith

theorem count_modular (A B : Finset α) :
    ((A ∪ B).card:ℝ)+(A ∩ B).card = A.card+(B.card:ℝ) := by
  exact_mod_cast card_union_add_card_inter A B

theorem sub (l : Lift α) (h : Rank α) (A B : Finset α) :
    l.value h (A ∪ B)+l.value h (A ∩ B) ≤ l.value h A + l.value h B := by
  have c : l.full (A ∩ B) = l.full A ∩ l.full B := by
    ext i; simp [full_in,subset_inter_iff]; tauto
  have u (Y : Finset α) : (A ∪ B) ∩ Y = A ∩ Y ∪ B ∩ Y := by ext; simp; tauto
  have i (Y : Finset α) : (A ∩ B) ∩ Y = A ∩ Y ∩ (B ∩ Y) := by ext; simp
  have m := count_modular (A ∩ l.pool) (B ∩ l.pool)
  rw [← u,← i] at m
  have d := discount h ((A ∪ B) ∩ l.M)
    (union_subset (full_mono (l:=l) (show A ⊆ A ∪ B from subset_union_left))
                  (full_mono (l:=l) subset_union_right))
  rw [show (A ∪ B) ∩ l.M ∪ (l.full A ∪ l.full B) = l.seen A ∪ l.seen B by
    rw [u]; unfold seen; ac_rfl] at d
  have s := h.mono (subset_inter
    (seen_mono (l:=l) (show A ∩ B ⊆ A from inter_subset_left))
    (seen_mono (l:=l) (show A ∩ B ⊆ B from inter_subset_right)))
  unfold value
  rw [c]
  change h (l.seen (A ∪ B)) - _ ≤ _ at d
  linarith [count_modular (l.full A) (l.full B),h.sub (l.seen A) (l.seen B)]

end EntGraph.Lift
#print axioms EntGraph.Lift.discount
#print axioms EntGraph.Lift.sub
