import Halve
import Mathlib.Data.List.Pairwise

/-! The capacity constraints behind a piece. A load lists payloads, base
coordinates, the side and the fresh helpers of one capacity. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

structure Load (α : Type) where
  pay : Finset α
  base : Finset α
  side : Finset α
  help : Finset α

def Load.jobs (l : Load α) : Jobs α := capacity (l.pay ∪ l.base) l.help l.side

/-- The requests of p are those of the loads ls. Data and helpers of p all occur. -/
structure Loads (p : Piece α) (X : Finset α) (ls : List (Load α)) : Prop where
  jobs : ∀ q, q ∈ p.jobs ↔ ∃ l ∈ ls, q ∈ l.jobs
  data : ∀ a ∈ p.data, ∃ l ∈ ls, a ∈ l.pay
  aux : ∀ a ∈ p.aux, ∃ l ∈ ls, a ∈ l.help
  pay : ∀ l ∈ ls, l.pay ⊆ p.data
  help : ∀ l ∈ ls, l.help ⊆ p.aux
  base : ∀ l ∈ ls, l.base ⊆ X
  side : ∀ l ∈ ls, l.side ⊆ X
  part : ∀ l ∈ ls, Disjoint l.base l.side
  apart : ls.Pairwise fun l m => Disjoint l.help m.help

namespace Loads
variable {p q : Piece α} {X : Finset α} {ls ms : List (Load α)}

theorem nil : Loads (Piece.nil : Piece α) X [] := by
  constructor <;> simp [Piece.nil]

theorem join (a : Loads p X ls) (b : Loads q X ms) (d : Disjoint p.aux q.aux) :
    Loads (p.join q) X (ls ++ ms) := by
  have two {P : Load α → Prop} (u : ∀ l ∈ ls, P l) (v : ∀ l ∈ ms, P l) : ∀ l ∈ ls ++ ms, P l :=
    fun l h => (List.mem_append.mp h).elim (u l) (v l)
  have ex (P : Load α → Prop) : (∃ l ∈ ls ++ ms, P l) ↔ (∃ l ∈ ls, P l) ∨ ∃ l ∈ ms, P l := by
    simp only [List.mem_append,or_and_right,exists_or]
  constructor
  · intro r
    rw [ex,← a.jobs,← b.jobs]
    exact mem_union
  · intro r h
    rw [ex]
    exact (mem_union.mp h).imp (a.data r) (b.data r)
  · intro r h
    rw [ex]
    exact (mem_union.mp h).imp (a.aux r) (b.aux r)
  · exact two (fun l h => (a.pay l h).trans subset_union_left)
      fun l h => (b.pay l h).trans subset_union_right
  · exact two (fun l h => (a.help l h).trans subset_union_left)
      fun l h => (b.help l h).trans subset_union_right
  · exact two a.base b.base
  · exact two a.side b.side
  · exact two a.part b.part
  · exact List.pairwise_append.mpr ⟨a.apart,b.apart,fun l h m k =>
      d.mono (a.help l h) (b.help m k)⟩

theorem token (x y : α) {A B : Finset α} (ha : A ⊆ X) (hb : B ⊆ X) (d : Disjoint A B) :
    Loads (Piece.token x y A B) X [⟨{x},A,B,{y}⟩] := by
  constructor <;> simp [Piece.token,Load.jobs,ha,hb,d]

/-- The three capacities of one halving. -/
def three (T : Finset α) (s : Step α) (k : ℕ) : List (Load α) :=
  [⟨T ∪ {s.y} ∪ {s.z},∅,∅,(range (k+2)).image s.wide⟩,⟨{s.y} ∪ {s.w},∅,∅,{s.left}⟩,
    ⟨{s.z} ∪ {s.w},∅,∅,{s.right}⟩]

theorem half (a : Loads p X ls) (s : Step α) (k : ℕ)
    (new : Disjoint p.aux ((range (k+2)).image s.wide ∪ {s.left} ∪ {s.right}))
    (d1 : Disjoint ((range (k+2)).image s.wide) {s.left})
    (d2 : Disjoint ((range (k+2)).image s.wide) {s.right}) (d3 : s.left ≠ s.right) :
    Loads (p.half s k) X (ls ++ three p.data s k) := by
  let r : Piece α := ⟨p.data ∪ {s.y} ∪ {s.z} ∪ {s.w},
    (range (k+2)).image s.wide ∪ {s.left} ∪ {s.right},
    capacity (p.data ∪ {s.y} ∪ {s.z}) ((range (k+2)).image s.wide) ∅ ∪
      capacity ({s.y} ∪ {s.w}) {s.left} ∅ ∪ capacity ({s.z} ∪ {s.w}) {s.right} ∅⟩
  have b : Loads r X (three p.data s k) := by
    constructor
    · intro q
      simp only [r,three,Load.jobs,union_empty,List.mem_cons,List.not_mem_nil,or_false,
        exists_eq_or_imp,exists_eq_left,mem_union,or_assoc]
    · intro x hx
      simp only [three,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
      simp only [r,mem_union] at hx ⊢
      tauto
    · intro x hx
      simp only [three,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
      simp only [r,mem_union] at hx ⊢
      tauto
    · simp only [three,List.forall_mem_cons,r]
      refine ⟨subset_union_left,?_,?_,by simp⟩ <;>
      · intro x hx
        simp only [mem_union] at hx ⊢
        tauto
    · simp only [three,List.forall_mem_cons,r]
      refine ⟨?_,?_,?_,by simp⟩ <;>
      · intro x hx
        simp only [mem_union]
        tauto
    · simp [three]
    · simp [three]
    · simp [three]
    · simp only [three,List.pairwise_cons,List.forall_mem_cons]
      refine ⟨⟨d1,d2,by simp⟩,⟨by simpa using d3,by simp⟩,by simp⟩
  have j := a.join b new
  have e : (p.join r).jobs = (p.half s k).jobs := by
    simp only [Piece.join,Piece.half,r,union_assoc]
  have e' : (p.join r).data = (p.half s k).data := by
    simp only [Piece.join,Piece.half,r,← union_assoc,union_idempotent]
  have e'' : (p.join r).aux = (p.half s k).aux := by
    simp only [Piece.join,Piece.half,r,union_assoc]
  have : p.join r = p.half s k := by
    cases h : p.join r
    cases h' : p.half s k
    rw [h,h'] at e e' e''
    simp only at e e' e''
    rw [e,e',e'']
  rwa [this] at j

end Loads
end EntGraph
#print axioms EntGraph.Loads.join
#print axioms EntGraph.Loads.half
