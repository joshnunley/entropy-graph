import Branch

/-! A payload has one additional slot for its incoming cycle request. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

def Piece.cost (p : Piece α) := 2*p.data.card+p.aux.card+p.jobs.card
def block (x n : ℕ) := n*(x+4*n+22)

theorem Piece.cost_join (p q : Piece α) : (p.join q).cost ≤ p.cost+q.cost := by
  simp only [cost,join]
  have a := card_union_le p.data q.data
  have b := card_union_le p.aux q.aux
  have c := card_union_le p.jobs q.jobs
  omega

variable {X : Finset α} {n k N : ℕ}
theorem Term.Good.cost {t : Term α} (a : t.Good X n) :
    (t.part X n).cost ≤ block X.card n := by
  have e := Nat.mul_le_mul_left n
    (Nat.add_le_add_right (Nat.add_le_add_right (card_le_card a.data) (3*n)) 10)
  obtain ⟨d,b,r⟩ := t.wire.size (t.input X) t.side n t.num
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 d) b)
    (r.trans e)) (le_of_eq ?_)
  unfold block
  ring

theorem Rows.cost {ts : List (Term α)} (a : ∀ t ∈ ts, t.Good X n) :
    (parts X n ts).cost ≤ ts.length * block X.card n := by
  induction ts with
  | nil => simp [parts,Piece.cost,Piece.nil]
  | cons t ts ih =>
    rw [parts,List.length_cons,add_mul,one_mul,add_comm (_ * _)]
    exact (Piece.cost_join _ _).trans
      (Nat.add_le_add (a t (by simp)).cost (ih fun r hr => a r (by simp [hr])))

theorem Rows.cost_pad (ps : List (α × α)) : (padding ps).cost ≤ 5*ps.length := by
  induction ps with
  | nil => simp [padding,Piece.cost,Piece.nil]
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨u,v,w⟩ := Piece.token_size x y ∅ ∅
    rw [card_empty] at w
    rw [padding,List.length_cons]
    refine (Piece.cost_join _ _).trans ?_
    unfold Piece.cost at *
    omega

theorem Branch.Good.cost {q : Branch α} (a : q.Good X n k N) :
    (q.piece X n).cost ≤ q.terms.length*block X.card n+5*k := by
  refine (Piece.cost_join _ _).trans (Nat.add_le_add (Rows.cost a.term)
    ((Rows.cost_pad _).trans (Nat.mul_le_mul_left 5 ?_)))
  rw [← a.size]
  omega

end EntGraph
#print axioms EntGraph.Term.Good.cost
#print axioms EntGraph.Rows.cost
#print axioms EntGraph.Rows.cost_pad
#print axioms EntGraph.Branch.Good.cost
