import Budget

/-! The count depends on bit length, including internal helpers. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

theorem Wire.size (s : Wire α) (A B : Finset α) (n c : ℕ) :
    (s.word A B n c).Fits (4*n) (n*(n+4)) (n*(A.card+3*n+10)) := by
  induction n generalizing c with
  | zero => simp [Wire.word,Piece.nil,Piece.Fits]
  | succ n ih =>
    let p := if 2^n ≤ c then (s.word A B n (c-2^n)).join
      (Piece.token (s.token n) (s.helper n) A B) else s.word A B n c
    have a : p.Fits (4*n+1) (n*(n+4)+1) (n*(A.card+3*n+10)+(A.card+2)) := by
      unfold p; split
      · exact (ih _).join (Piece.token_size _ _ _ _)
      exact (ih _).raise (by omega) (by omega) (by omega)
    rw [Wire.word]
    exact (a.half (s.step n) (2*n)).raise (by omega)
      (le_of_eq (by ring)) (le_of_eq (by ring))

end EntGraph
#print axioms EntGraph.Wire.size
