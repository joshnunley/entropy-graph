import Halve
import Mathlib.Tactic.FieldSimp

/-! Binary scaling. The highest bit adds the last primitive. Thus
the execution order from the empty list is least significant first. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

structure Wire (α : Type) where
  token : ℕ → α
  helper : ℕ → α
  step : ℕ → Step α

namespace Wire
variable (s : Wire α) (A B : Finset α)

def word : ℕ → ℕ → Piece α
  | 0, _ => Piece.nil
  | n+1, c =>
    let p := if 2^n ≤ c then (word n (c-2^n)).join (Piece.token (s.token n) (s.helper n) A B)
             else word n c
    p.half (s.step n) (2*n)

variable {A B X : Finset α}

theorem sound (h : Rank α) (a : A ⊆ X) (b : B ⊆ X) {n c : ℕ} (small : c < 2^n) :
    (s.word A B n c).Sound h X (2*n + (c:ℝ)/2^n * (1-h.cond A B)) := by
  induction n generalizing c with
  | zero =>
    rw [pow_zero] at small
    simp only [word,show c = 0 by omega,Nat.cast_zero,mul_zero,zero_div,zero_mul,add_zero]
    exact Piece.nil_sound
  | succ n ih =>
    rw [pow_succ] at small
    rw [word]
    split
    · rename_i w
      have old := ih (c:=c-2^n) (by omega)
      have add := old.join (Piece.token_sound (s.token n) (s.helper n) a b)
      rw [Nat.cast_sub w,Nat.cast_pow,Nat.cast_ofNat,add_assoc] at add
      rw [← show ((2*n:ℕ):ℝ) = 2*n by simp] at add
      refine (Piece.Sound.half (s.step n) (2*n) add).raise ?_
      push_cast; rw [pow_succ]; apply le_of_eq; field_simp; ring
    · rename_i w
      have old := ih (c:=c) (by omega)
      have h' : (s.word A B n c).Sound h X (((2*n:ℕ):ℝ)+c/2^n*(1-h.cond A B)) := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using old
      refine (Piece.Sound.half (s.step n) (2*n) h').raise ?_
      push_cast; rw [pow_succ]; apply le_of_eq; field_simp

end Wire
end EntGraph
#print axioms EntGraph.Wire.sound
