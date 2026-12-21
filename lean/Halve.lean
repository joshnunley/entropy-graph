import Piece

/-! Three fresh payload coordinates per bit. The old payload
appears in one new capacity. No second copy is required. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

theorem twice (h : Rank α) (T Y Z W X : Finset α) :
    2 * h.cond (T ∪ Y ∪ Z ∪ W) X ≤ h.cond T X + h.cond (T ∪ Y ∪ Z) X +
      h.cond (Y ∪ W) X + h.cond (Z ∪ W) X := by
  have a := h.more W (Y ∪ X) (T ∪ Y ∪ Z ∪ X) (by grind)
  have b := h.csub (T ∪ Y) (Z ∪ W) X
  rw [← union_assoc] at b
  have c := h.csub T Y X
  have d := h.split W (T ∪ Y ∪ Z) X
  have e := h.split W Y X
  rw [union_comm W] at d e
  linarith

structure Step (α : Type) where
  y : α
  z : α
  w : α
  wide : ℕ → α
  left : α
  right : α

namespace Piece
variable (p : Piece α) (s : Step α) (k : ℕ)
def half : Piece α :=
  let M := (range (k+2)).image s.wide
  ⟨p.data ∪ {s.y} ∪ {s.z} ∪ {s.w}, p.aux ∪ M ∪ {s.left} ∪ {s.right},
    p.jobs ∪ capacity (p.data ∪ {s.y} ∪ {s.z}) M ∅ ∪
      capacity ({s.y} ∪ {s.w}) {s.left} ∅ ∪ capacity ({s.z} ∪ {s.w}) {s.right} ∅⟩

variable {p} {h : Rank α} {X : Finset α} {v : ℝ}

theorem Sound.half (hp : p.Sound h X (k+v)) :
    (p.half s k).Sound h X (k+2+v/2) := by
  intro e
  simp only [Piece.half,valid_union] at e
  obtain ⟨⟨⟨u,a⟩,b⟩,c⟩ := e
  obtain ⟨d,m⟩ := hp u
  constructor
  · simp only [Piece.half]
    exact (((d.grow (by grind)).pair ((valid_capacity.mp a).1.grow (by grind))).pair
      ((valid_capacity.mp b).1.grow (by grind))).pair ((valid_capacity.mp c).1.grow (by grind))
  have big := (h.cap _ X).trans (plain a)
  have size : (((range (k+2)).image s.wide).card:ℝ) ≤ k+2 := by
    exact_mod_cast (card_image_le.trans (card_range (k+2)).le)
  have x := (h.cap _ X).trans (plain b)
  have y := (h.cap _ X).trans (plain c)
  simp only [card_singleton,Nat.cast_one] at x y
  simp only [Piece.half]
  linarith [twice h p.data {s.y} {s.z} {s.w} X]

end Piece
end EntGraph
#print axioms EntGraph.twice
#print axioms EntGraph.Piece.Sound.half
