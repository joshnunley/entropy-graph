import Request

/-! A compiled piece has a visible payload and auxiliary coordinates.
A sound piece limits the conditional rank of the payload, and all
auxiliaries are recoverable once the base and payload are known. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

structure Piece (α : Type) where
  data : Finset α
  aux : Finset α
  jobs : Jobs α

namespace Piece
def nil : Piece α := ⟨∅,∅,∅⟩
def join (p q : Piece α) : Piece α :=
  ⟨p.data ∪ q.data,p.aux ∪ q.aux,p.jobs ∪ q.jobs⟩

def token (x y : α) (A B : Finset α) : Piece α :=
  ⟨{x},{y},capacity ({x} ∪ A) {y} B⟩

def Sound (p : Piece α) (h : Rank α) (X : Finset α) (v : ℝ) :=
  Valid h p.jobs → h.Gets p.aux (p.data ∪ X) ∧ h.cond p.data X ≤ v

variable {p q : Piece α} {h : Rank α} {X : Finset α} {v w : ℝ}

theorem Sound.raise (a : p.Sound h X v) (b : v ≤ w) : p.Sound h X w :=
  fun d => ⟨(a d).1,(a d).2.trans b⟩

theorem Sound.join (a : p.Sound h X v) (b : q.Sound h X w) :
    (p.join q).Sound h X (v+w) := by
  intro e
  obtain ⟨u,t⟩ := valid_union.mp e
  obtain ⟨a₁,a₂⟩ := a u
  obtain ⟨b₁,b₂⟩ := b t
  exact ⟨(a₁.grow (union_subset_union subset_union_left (Subset.refl _))).pair
    (b₁.grow (union_subset_union subset_union_right (Subset.refl _))),
    (h.csub _ _ _).trans (add_le_add a₂ b₂)⟩

theorem nil_sound : (nil : Piece α).Sound h X 0 := by
  intro _
  exact ⟨Rank.gets (empty_subset _),by simp [nil,Rank.cond]⟩

theorem token_sound (x y : α) {A B : Finset α} (a : A ⊆ X) (b : B ⊆ X) :
    (token x y A B).Sound h X (1 - h.cond A B) := by
  intro e
  change Valid h (capacity ({x} ∪ A) {y} B) at e
  have cap := width e
  rw [card_singleton,Nat.cast_one,h.split] at cap
  have less := h.more {x} (A ∪ B) X (union_subset a b)
  refine ⟨(valid_capacity.mp e).1.grow ?_,show h.cond {x} X ≤ _ by linarith⟩
  exact union_subset (union_subset_union (Subset.refl _) a) (b.trans subset_union_right)

theorem free_sound (x y : α) : (token x y ∅ ∅).Sound h X 1 := by
  simpa only [Rank.cond,empty_union,sub_self,sub_zero] using
    token_sound (h:=h) (X:=X) x y (empty_subset _) (empty_subset _)

end Piece
end EntGraph
#print axioms EntGraph.Piece.Sound.join
#print axioms EntGraph.Piece.token_sound
#print axioms EntGraph.Piece.free_sound
