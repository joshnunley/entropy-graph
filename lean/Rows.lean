import Term

noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]
namespace Rows
variable (X : Finset α) (n : ℕ)
def mark (ts : List (Term α)) (g : Finset α → ℝ) := (ts.map (fun t => t.value g)).sum
def plus (ts : List (Term α)) := (ts.map Term.positive).sum
def minus (ts : List (Term α)) := (ts.map Term.negative).sum
def debit (ts : List (Term α)) := (ts.map Term.debit).sum
def parts : List (Term α) → Piece α
  | [] => Piece.nil
  | t :: ts => (t.part X n).join (parts ts)
def padding : List (α × α) → Piece α
  | [] => Piece.nil
  | (x,y) :: jobs => (Piece.token x y ∅ ∅).join (padding jobs)

theorem pad (h : Rank α) (ps : List (α × α)) :
    (padding ps).Sound h X ps.length := by
  induction ps with
  | nil => simpa [padding] using (Piece.nil_sound (h:=h) (X:=X))
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    simp only [padding,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm _ (1:ℝ)]
    exact (Piece.free_sound _ _).join ih

variable {X n} {ts : List (Term α)}
theorem sound (h : Rank α) (a : ∀ t ∈ ts, t.Good X n) :
    (parts X n ts).Sound h X (2*n*ts.length+(minus ts+mark ts h+plus ts*(1-h X))/2^n) := by
  induction ts with
  | nil =>
    simp [parts,mark,minus,plus]
    exact Piece.nil_sound
  | cons t ts ih =>
    refine (((a t (by simp)).sound h).join (ih fun r hr => a _ (by simp [hr]))).raise
      (le_of_eq ?_)
    simp [minus,plus,mark]
    ring

theorem floor (a : ∀ t ∈ ts, t.set ⊆ X) (g : Finset α → ℝ) (z : g ∅ = 0)
    (e : ∀ A ⊆ X, 0 ≤ g A ∧ g A ≤ 1) : -(debit ts:ℝ) ≤ mark ts g := by
  induction ts with
  | nil => simp [debit,mark]
  | cons t ts ih =>
    have w := add_le_add (Term.floor g z (a t (by simp)) e)
      (ih fun r hr => a _ (by simp [hr]))
    simp only [debit,mark,List.map_cons,List.sum_cons,Nat.cast_add] at w ⊢
    linarith

theorem ray (a : ∀ t ∈ ts, t.set ⊆ X) (h : Rank α) (g : Finset α → ℝ)
    (eq : ∀ A ⊆ X, h A = h X*g A) : mark ts h = h X*mark ts g := by
  induction ts with
  | nil => simp [mark]
  | cons t ts ih =>
    have r := ih fun r hr => a _ (by simp [hr])
    simp only [mark,List.map_cons,List.sum_cons] at r ⊢
    rw [r,mul_add]
    unfold Term.value
    rw [eq _ (a _ (by simp))]
    split <;> ring
end Rows
end EntGraph
#print axioms EntGraph.Rows.pad
#print axioms EntGraph.Rows.sound
#print axioms EntGraph.Rows.floor
#print axioms EntGraph.Rows.ray
