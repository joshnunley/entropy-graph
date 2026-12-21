import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rank calculus for unit coordinates. The ambient supply of names
can be infinite. The actual circuits use only finite sets. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

structure Rank (α : Type) [DecidableEq α] where
  val : Finset α → ℝ
  zero : val ∅ = 0
  mono : Monotone val
  sub (A B : Finset α) : val (A ∪ B) + val (A ∩ B) ≤ val A + val B
  unit (i : α) : val {i} ≤ 1

namespace Rank
instance : CoeFun (Rank α) (fun _ => Finset α → ℝ) := ⟨val⟩
variable (h : Rank α) (A B C D : Finset α)

def cond := h (A ∪ B) - h B
def Gets : Prop := h.cond A B = 0

theorem nn : 0 ≤ h A := h.zero.ge.trans (h.mono (empty_subset _))
theorem cpos : 0 ≤ h.cond A B := sub_nonneg.mpr (h.mono subset_union_right)

theorem split : h.cond (A ∪ B) C = h.cond A (B ∪ C) + h.cond B C := by
  simp [cond,union_assoc]

theorem less (e : A ⊆ B) : h.cond A C ≤ h.cond B C :=
  sub_le_sub (h.mono (union_subset_union e (Subset.refl _))) le_rfl

theorem more (e : B ⊆ C) : h.cond A C ≤ h.cond A B := by
  have t := h.sub (A ∪ B) C
  rw [union_assoc,union_eq_right.mpr e] at t
  have s := h.mono (subset_inter (show B ⊆ A ∪ B from subset_union_right) e)
  unfold cond; linarith

theorem csub : h.cond (A ∪ B) C ≤ h.cond A C + h.cond B C := by
  rw [h.split]
  exact add_le_add (h.more _ _ _ subset_union_right) le_rfl

theorem cap : h.cond A B ≤ h A := by
  simpa [cond,h.zero] using h.more A ∅ B (empty_subset _)

theorem bound : h A ≤ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,← singleton_union]
    have x := h.cap {a} A
    unfold cond at x
    linarith [h.unit a]

variable {h A B C D}

theorem gets (e : A ⊆ B) : h.Gets A B := by simp [Gets,cond,union_eq_right.mpr e]

theorem Gets.grow (r : h.Gets A B) (e : B ⊆ C) : h.Gets A C :=
  le_antisymm ((h.more A B C e).trans_eq r) (h.cpos _ _)

theorem Gets.shrink (r : h.Gets A B) (e : C ⊆ A) : h.Gets C B :=
  le_antisymm ((h.less C A B e).trans_eq r) (h.cpos _ _)

theorem Gets.pair (r : h.Gets A C) (s : h.Gets B C) : h.Gets (A ∪ B) C := by
  unfold Gets at *
  rw [h.split,show h.cond A (B ∪ C) = 0 from Gets.grow r subset_union_right,s,add_zero]

theorem Gets.price (r : h.Gets A B) (C : Finset α) : h.cond A C ≤ h.cond B C := by
  refine le_trans (h.less _ (A ∪ B) _ subset_union_left) ?_
  rw [h.split,show h.cond A (B ∪ C) = 0 from r.grow subset_union_left,zero_add]

theorem Gets.trans (r : h.Gets A B) (s : h.Gets B C) : h.Gets A C :=
  le_antisymm ((r.price C).trans_eq s) (h.cpos _ _)

theorem Gets.rank (r : h.Gets A B) : h A ≤ h B := by
  simpa [cond,h.zero] using r.price ∅

end Rank
end EntGraph
#print axioms EntGraph.Rank.split
#print axioms EntGraph.Rank.more
#print axioms EntGraph.Rank.bound
#print axioms EntGraph.Rank.Gets.pair
#print axioms EntGraph.Rank.Gets.price
#print axioms EntGraph.Rank.Gets.trans
