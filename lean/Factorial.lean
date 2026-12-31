import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Elementary bounds for log a! and the growth rate of multinomial coefficients. -/
noncomputable section
open Finset Filter Topology
namespace EntGraph

def slip (a : ℕ) : ℝ := Real.log a.factorial - (a * Real.log a - a)

theorem slip_nn (a : ℕ) : 0 ≤ slip a := by
  induction a with
  | zero => simp [slip]
  | succ a ih =>
    unfold slip at ih ⊢
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    rcases Nat.eq_zero_or_pos a with rfl | p
    · simp
    have q : (0:ℝ) < a := by exact_mod_cast p
    have l := Real.log_le_sub_one_of_pos (show (0:ℝ) < (a+1:ℕ)/a by positivity)
    rw [Real.log_div (by positivity) q.ne'] at l
    have m := mul_le_mul_of_nonneg_left l q.le
    have e : (a:ℝ) * (((a+1:ℕ):ℝ)/a - 1) = 1 := by push_cast; field_simp; ring
    rw [e] at m
    push_cast at *
    linarith

theorem slip_le (a : ℕ) : slip a ≤ Real.log a + 1 := by
  induction a with
  | zero => simp [slip]
  | succ a ih =>
    unfold slip at ih ⊢
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    rcases Nat.eq_zero_or_pos a with rfl | p
    · simp
    have q : (0:ℝ) < a := by exact_mod_cast p
    have l := Real.log_le_sub_one_of_pos (show (0:ℝ) < (a:ℝ)/(a+1) by positivity)
    rw [Real.log_div q.ne' (by positivity)] at l
    have m := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ a+1 by positivity)
    have e : ((a:ℝ)+1) * ((a:ℝ)/(a+1) - 1) = -1 := by field_simp; ring
    rw [e] at m
    push_cast at *
    linarith

end EntGraph
#print axioms EntGraph.slip_nn
#print axioms EntGraph.slip_le
