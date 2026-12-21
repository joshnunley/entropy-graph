import Binary

/-! Count coordinates and single-target recovery requests before the
lift. Overlaps of labels can only decrease these upper bounds. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

namespace Piece
def Fits (p : Piece α) (d a r : ℕ) :=
  p.data.card ≤ d ∧ p.aux.card ≤ a ∧ p.jobs.card ≤ r

variable {p q : Piece α} {d a r e b t : ℕ}

omit [DecidableEq α] in
theorem Fits.raise (s : p.Fits d a r) (x : d ≤ e) (y : a ≤ b) (z : r ≤ t) : p.Fits e b t :=
  ⟨s.1.trans x,s.2.1.trans y,s.2.2.trans z⟩

theorem Fits.join (s : p.Fits d a r) (u : q.Fits e b t) : (p.join q).Fits (d+e) (a+b) (r+t) :=
  ⟨(card_union_le _ _).trans (Nat.add_le_add s.1 u.1),
    (card_union_le _ _).trans (Nat.add_le_add s.2.1 u.2.1),
    (card_union_le _ _).trans (Nat.add_le_add s.2.2 u.2.2)⟩

theorem token_size (x y : α) (A B : Finset α) : (token x y A B).Fits 1 1 (A.card+2) := by
  refine ⟨(card_singleton _).le,(card_singleton _).le,(capacity_size _ _ _).trans ?_⟩
  have w := card_union_le ({x}:Finset α) A
  simp only [card_singleton] at *
  omega

theorem Fits.half (s : p.Fits d a r) (g : Step α) (k : ℕ) :
    (p.half g k).Fits (d+3) (a+k+4) (r+k+d+10) := by
  have add (A : Finset α) (x : α) : (A ∪ {x}).card ≤ A.card + 1 := by
    simpa using card_union_le A {x}
  have M : ((range (k+2)).image g.wide).card ≤ k+2 := card_image_le.trans (card_range _).le
  have pair (x y : α) : ({x} ∪ {y} : Finset α).card ≤ 2 :=
    (add _ _).trans (by simp)
  simp only [Fits,Piece.half]
  obtain ⟨u,v,w⟩ := s
  constructor
  · exact (add _ _).trans (Nat.add_le_add_right ((add _ _).trans
      (Nat.add_le_add_right ((add _ _).trans (Nat.add_le_add_right u 1)) 1)) 1)
  constructor
  · refine le_trans (add _ _) ?_
    have h1 := card_union_le p.aux ((range (k+2)).image g.wide)
    have h2 := add (p.aux ∪ (range (k+2)).image g.wide) g.left
    omega
  have base : (p.data ∪ {g.y} ∪ {g.z}).card ≤ d+2 :=
    (add _ _).trans (Nat.add_le_add_right ((add _ _).trans (Nat.add_le_add_right u 1)) 1)
  have two (x y z : α) : (capacity ({x} ∪ {y}) {z} ∅).card ≤ 3 :=
    (capacity_size _ _ _).trans (Nat.add_le_add (card_singleton z).le (pair x y))
  refine le_trans (card_union_le _ _) (le_trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add w ((capacity_size _ _ _).trans (Nat.add_le_add M base)))) (two _ _ _)))
    (two _ _ _)) ?_)
  omega

end Piece
end EntGraph
#print axioms EntGraph.Piece.Fits.join
#print axioms EntGraph.Piece.Fits.half
