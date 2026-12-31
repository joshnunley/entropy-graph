import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A set C in a finite additive group covers the group by few translates. -/
noncomputable section
open Finset
namespace EntGraph
variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- Some translate of C covers an average share of U. -/
theorem shift_step (C U : Finset Γ) : ∃ z : Γ,
    ((U.filter fun x => x - z ∉ C).card : ℝ) ≤ U.card * (1 - C.card / Fintype.card Γ) := by
  have Q : (0:ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  by_contra no
  push Not at no
  have total : ∑ z : Γ, ((U.filter fun x => x - z ∉ C).card : ℝ) =
      U.card * (Fintype.card Γ - C.card) := by
    have inner (x : Γ) : ((univ.filter fun z => x - z ∉ C).card : ℝ) = Fintype.card Γ - C.card := by
      have a := card_filter_add_card_filter_not (s:=(univ : Finset Γ)) (fun z => x - z ∈ C)
      have b : (univ.filter fun z => x - z ∈ C).card = C.card := by
        refine card_bij (fun z _ => x - z) (fun z h => (mem_filter.mp h).2) ?_ ?_
        · intro z _ y _ h
          exact sub_right_injective h
        intro y hy
        exact ⟨x - y,by simpa using hy,by simp⟩
      rw [b,card_univ] at a
      rw [← a]; push_cast; ring
    simp_rw [card_filter,Nat.cast_sum]
    rw [sum_comm]
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun x _ => ?_
    rw [← inner x,card_filter,Nat.cast_sum]
  have h := sum_lt_sum_of_nonempty (s:=(univ : Finset Γ)) univ_nonempty fun z _ => no z
  rw [total,sum_const,card_univ,nsmul_eq_mul] at h
  have : (Fintype.card Γ:ℝ) * (U.card * (1 - C.card / Fintype.card Γ)) =
      U.card * (Fintype.card Γ - C.card) := by field_simp
  linarith

theorem shift_many (C : Finset Γ) (N : ℕ) : ∃ z : Fin N → Γ,
    ((univ.filter fun x => ∀ i, x - z i ∉ C).card : ℝ) ≤
      Fintype.card Γ * (1 - C.card / Fintype.card Γ)^N := by
  have Q : (0:ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  induction N with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ N ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨y,hy⟩ := shift_step C (univ.filter fun x => ∀ i, x - z i ∉ C)
    refine ⟨Fin.cons y z,?_⟩
    have e : (univ.filter fun x => ∀ i : Fin (N+1), x - (Fin.cons y z : Fin (N+1) → Γ) i ∉ C) =
        (univ.filter fun x => ∀ i, x - z i ∉ C).filter fun x => x - y ∉ C := by
      ext x
      simp [Fin.forall_fin_succ,and_comm]
    rw [e]
    refine hy.trans ?_
    rw [pow_succ,← mul_assoc]
    refine mul_le_mul_of_nonneg_right hz ?_
    rw [sub_nonneg,div_le_one Q]
    exact_mod_cast card_le_univ C

/-- About (Q/|C|) log Q translates of C cover a group of order Q. -/
theorem cover {C : Finset Γ} {N : ℕ}
    (big : Real.log (Fintype.card Γ) * (Fintype.card Γ / C.card) < N) (ne : C.Nonempty) :
    ∃ z : Fin N → Γ, ∀ x, ∃ i, x - z i ∈ C := by
  have Q : (0:ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have K : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr ne
  obtain ⟨z,hz⟩ := shift_many C N
  have small : (Fintype.card Γ:ℝ) * (1 - C.card / Fintype.card Γ)^N < 1 := by
    have a : (1 - (C.card:ℝ) / Fintype.card Γ)^N ≤ Real.exp (-(C.card / Fintype.card Γ) * N) := by
      rw [mul_comm,Real.exp_nat_mul]
      refine pow_le_pow_left₀ ?_ ?_ N
      · rw [sub_nonneg,div_le_one Q]
        exact_mod_cast card_le_univ C
      have := Real.add_one_le_exp (-((C.card:ℝ) / Fintype.card Γ))
      linarith
    calc (Fintype.card Γ:ℝ) * (1 - C.card / Fintype.card Γ)^N
        ≤ Real.exp (Real.log (Fintype.card Γ)) * Real.exp (-(C.card / Fintype.card Γ) * N) := by
          rw [Real.exp_log Q]
          exact mul_le_mul_of_nonneg_left a Q.le
      _ < 1 := by
        rw [← Real.exp_add,Real.exp_lt_one_iff]
        have := mul_lt_mul_of_pos_right big (div_pos K Q)
        have e : Real.log (Fintype.card Γ) * (Fintype.card Γ / C.card) * (C.card / Fintype.card Γ) =
            Real.log (Fintype.card Γ) := by field_simp
        rw [e] at this
        linarith
  have none := hz.trans_lt small
  rw [Nat.cast_lt_one,card_eq_zero,filter_eq_empty_iff] at none
  refine ⟨z,fun x => ?_⟩
  simpa using none (mem_univ x)

end EntGraph
#print axioms EntGraph.cover
