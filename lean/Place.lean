import Layout
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max

/-! One common string of w symbols. Every branch places its payloads on it so
that they cover it, with lengths rounded down to whole symbols. -/
noncomputable section
open Finset
namespace EntGraph
open Node

/-- Sets of prescribed sizes cover w positions when the sizes add up to at least w. -/
theorem place {α : Type} [DecidableEq α] (T : Finset α) (s : α → ℕ) {w : ℕ}
    (h : w ≤ ∑ a ∈ T, s a) : ∃ P : α → Finset (Fin w), (∀ a, (P a).card ≤ s a) ∧
      ∀ x, ∃ a ∈ T, x ∈ P a := by
  have gen : ∀ U : Finset (Fin w), U.card ≤ ∑ a ∈ T, s a → ∃ P : α → Finset (Fin w),
      (∀ a, (P a).card ≤ s a) ∧ ∀ x ∈ U, ∃ a ∈ T, x ∈ P a := by
    clear h
    induction T using Finset.induction_on with
    | empty =>
      intro U hU
      rw [sum_empty,Nat.le_zero,card_eq_zero] at hU
      exact ⟨fun _ => ∅,fun _ => Nat.zero_le _,by simp [hU]⟩
    | @insert b T nb ih =>
      intro U hU
      rw [sum_insert nb] at hU
      obtain ⟨R,hR,cR⟩ := exists_subset_card_eq (min_le_right (s b) U.card)
      obtain ⟨P,hP,cov⟩ := ih (U \ R) (by rw [card_sdiff_of_subset hR,cR]; omega)
      refine ⟨Function.update P b R,fun a => ?_,fun x hx => ?_⟩
      · by_cases e : a = b
        · subst e
          rw [Function.update_self,cR]
          exact min_le_left _ _
        rw [Function.update_of_ne e]
        exact hP a
      by_cases r : x ∈ R
      · exact ⟨b,mem_insert_self _ _,by rwa [Function.update_self]⟩
      obtain ⟨a,ha,k⟩ := cov x (mem_sdiff.mpr ⟨hx,r⟩)
      refine ⟨a,mem_insert_of_mem ha,?_⟩
      rwa [Function.update_of_ne (by rintro rfl; exact nb ha)]
  obtain ⟨P,hP,cov⟩ := gen univ (by simpa using h)
  exact ⟨P,hP,fun x => cov x (mem_univ x)⟩

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}

/-- A common string of w symbols at width t. The payload a holds the symbols in P a. -/
structure Layout (c : Fin (m+1) → Finset V →₀ ℤ) (g : Rank (Node V (Fin (m+1)))) (t w : ℕ)
    (P : Node V (Fin (m+1)) → Finset (Fin w)) : Prop where
  small : ∀ a, (P a).card ≤ t
  full : ∀ i x, ∃ a ∈ (rowPiece c i).data, x ∈ P a
  paid : ∀ l ∈ loads c, t * g.cond l.base l.side + (l.pay.biUnion P).card ≤ t * l.help.card

variable (c : Fin (m+1) → Finset V →₀ ℤ) (g : Rank (Node V (Fin (m+1))))

/-- The bound of branch i on the whole storage value, for base ranks g. -/
def total (i : Fin (m+1)) : ℝ := cap c + (top c + (branch c i).mark g +
  Rows.plus (branch c i).terms * (1-g (sites univ)))/2^bits c

variable {c g}

theorem layout (one : g (sites univ) ≤ 1) (t : ℕ) :
    ∃ (w : ℕ) (P : Node V (Fin (m+1)) → Finset (Fin w)), Layout c g t w P ∧
      ∃ i, t * total c g i ≤ w + (program c).core.data.card := by
  let s : Node V (Fin (m+1)) → ℕ := fun a => ⌊t * len c g a⌋₊
  have s1 (a) : (s a : ℝ) ≤ t * len c g a :=
    Nat.floor_le (mul_nonneg t.cast_nonneg (len_range one a).1)
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset (Fin (m+1)))
    (fun i => ∑ a ∈ (rowPiece c i).data, s a) univ_nonempty
  let w := ∑ a ∈ (rowPiece c i).data, s a
  choose Q q1 q2 using fun j => place (rowPiece c j).data s (hi j (mem_univ j))
  let P : Node V (Fin (m+1)) → Finset (Fin w) := fun a =>
    match a.row with
    | some j => Q j a
    | none => ∅
  have P1 (a) : (P a).card ≤ s a := by
    simp only [P]
    cases a.row with
    | none => simp
    | some j => exact q1 j a
  refine ⟨w,P,⟨fun a => ?_,fun j x => ?_,fun l hl => ?_⟩,i,?_⟩
  · refine (P1 a).trans ?_
    have : (s a : ℝ) ≤ t := (s1 a).trans
      (mul_le_of_le_one_right t.cast_nonneg (len_range one a).2)
    exact_mod_cast this
  · obtain ⟨a,ha,h⟩ := q2 j x
    refine ⟨a,ha,?_⟩
    simp only [P,((row_names j).1 a ha).1]
    exact h
  · have h := mul_le_mul_of_nonneg_left (all_paid (c:=c) one l hl) (Nat.cast_nonneg (α:=ℝ) t)
    have k : ((l.pay.biUnion P).card : ℝ) ≤ t * ∑ a ∈ l.pay, len c g a := by
      rw [mul_sum]
      refine le_trans ?_ (sum_le_sum fun a _ => s1 a)
      exact_mod_cast card_biUnion_le.trans (sum_le_sum fun a _ => P1 a)
    rw [mul_add] at h
    linarith
  have e : total c g i = ∑ a ∈ (rowPiece c i).data, len c g a := (row_paid i).1.symm
  rw [e,mul_sum]
  have : ∑ a ∈ (rowPiece c i).data, (t:ℝ) * len c g a ≤
      ∑ a ∈ (rowPiece c i).data, ((s a : ℝ) + 1) :=
    sum_le_sum fun a _ => (Nat.lt_floor_add_one _).le
  refine this.trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  push_cast [w]
  exact add_le_add le_rfl (by exact_mod_cast card_le_card (row_data c i))

end Compile
end EntGraph
#print axioms EntGraph.place
#print axioms EntGraph.Compile.layout
