import Length

/-! Signed terms. A negative term on the empty set represents the
free adjustment N-Nᵢ. Count this in N, but never in the slope debit. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

structure Term (α : Type) where
  wire : Wire α
  set : Finset α
  pos : Bool
  num : ℕ

namespace Term
variable (t : Term α) (X : Finset α) (n : ℕ)
def positive := if t.pos then t.num else 0
def negative := if t.pos then 0 else t.num
def debit := if t.set = ∅ then 0 else t.negative
def value (g : Finset α → ℝ) := if t.pos then t.num*g t.set else -(t.num*g t.set)
def input := if t.pos then X \ t.set else t.set
def side := if t.pos then t.set else ∅
def part := t.wire.word (t.input X) t.side n t.num
def Good := t.set ⊆ X ∧ t.num < 2^n

variable {t X n}
theorem Good.data (a : t.Good X n) : t.input X ⊆ X := by
  unfold input; split
  · exact sdiff_subset
  exact a.1

theorem Good.sound (a : t.Good X n) (h : Rank α) :
    (t.part X n).Sound h X (2*n+(t.negative+t.value h+t.positive*(1-h X))/2^n) := by
  have b : t.side ⊆ X := by
    unfold side; split
    · exact a.1
    exact empty_subset _
  refine (t.wire.sound h a.data b a.2).raise (le_of_eq ?_)
  by_cases p : t.pos = true
  · simp only [input,side,Rank.cond,negative,value,positive,p,if_true,Nat.cast_zero,
      zero_add,sdiff_union_of_subset a.1]
    ring
  simp [input,side,Rank.cond,negative,value,positive,p,h.zero]
  ring

theorem floor (g : Finset α → ℝ) (z : g ∅ = 0) (a : t.set ⊆ X)
    (e : ∀ A ⊆ X, 0 ≤ g A ∧ g A ≤ 1) :
    -(t.debit:ℝ) ≤ t.value g := by
  by_cases s : t.set = ∅
  · simp [debit,s,value,z]
  obtain ⟨l,u⟩ := e _ a
  by_cases p : t.pos = true
  · simpa [value,debit,s,negative,p] using mul_nonneg (Nat.cast_nonneg (α:=ℝ) t.num) l
  simpa [value,debit,s,negative,p] using
    mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) t.num)
end Term
end EntGraph
#print axioms EntGraph.Term.Good.sound
#print axioms EntGraph.Term.floor
