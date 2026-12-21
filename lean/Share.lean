import Request

/-! The share converse from actual singleton requests. Rather than
maximizing defects first, use each bundle's available slack. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]
variable {h : Rank α} {j r : α} {B M T : Finset α}

def slack (h : Rank α) (M T : Finset α) := T.card - 1 - h.cond T M

theorem share_price (x : j ∈ M) (b : B ⊆ M) (t : r ∈ T)
    (main : h.Gets {j} T) (share : h.Gets {r} (T.erase r ∪ B)) :
    h.cond {j} B ≤ slack h M T := by
  let W := T.erase r
  have f : {r} ∪ W = T := by simp [W,insert_erase t]
  have e : h.Gets T (W ∪ B) := by
    rw [← f]
    exact share.pair (Rank.gets subset_union_left)
  have m := main.trans e
  have a : h.cond (W ∪ {j}) B = h.cond W B := by
    rw [union_comm,h.split,show h.cond {j} (W ∪ B) = 0 from m,zero_add]
  have u : h.cond T M = h.cond W M := by
    rw [← f,h.split,show h.cond {r} (W ∪ M) = 0 from
      share.grow (union_subset_union (Subset.refl _) b),zero_add]
  have cmp := h.more W ({j} ∪ B) M (union_subset (singleton_subset_iff.mpr x) b)
  have cap := (h.cap W B).trans (h.bound _)
  have card : (T.card:ℝ) = W.card+1 := by
    exact_mod_cast (show T.card = W.card+1 by unfold W; rw [card_erase_add_one t])
  rw [h.split] at a
  unfold slack
  linarith

theorem bundle_sum (h : Rank α) (J M : Finset α) (T : α → Finset α) :
    h.cond (J.biUnion T) M ≤ ∑ j ∈ J, h.cond (T j) M := by
  induction J using Finset.induction_on with
  | empty => simp [Rank.cond]
  | @insert x J v ih =>
    rw [biUnion_insert,sum_insert v]
    exact (h.csub _ _ _).trans (add_le_add le_rfl ih)

theorem share_total (h : Rank α) (M : Finset α) (T : α → Finset α) :
    h (M.biUnion T ∪ M) ≤ (∑ j ∈ M, (((T j).card:ℝ)-1)) +
      (h M - ∑ j ∈ M, slack h M (T j)) := by
  simp only [slack,sum_sub_distrib]
  have b := bundle_sum h M M T
  unfold Rank.cond at b ⊢
  linarith

end EntGraph
#print axioms EntGraph.share_price
#print axioms EntGraph.bundle_sum
#print axioms EntGraph.share_total
