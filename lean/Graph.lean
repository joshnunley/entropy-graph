import LiftExact
import Size
import Converse

/-! Combine the compiler and share lift at actual graph requests.
R is measured in cleared units. The normalized polymatroid class
is represented by all Rank functions normalized on the base. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]
theorem Lift.Clean.size {l : Lift α} (a : l.Clean) :
    l.vertices.card = l.M.card+l.old.card := by
  change (l.pool ∪ l.M).card = _
  rw [card_union_of_disjoint a.fresh,a.card,add_comm]

namespace Program
variable (c : Program α) (f : α × Finset α → α)
def graph : Lift α := ⟨c.nodes,c.jobs,f⟩

def profiles (X : Finset α) := {g : Finset α → ℝ |
    ∃ h : Rank α, 0 < h X ∧ g = scale h X}

variable {c f}
theorem size_graph (a : c.Good) (b : (c.graph f).Clean) :
    (c.graph f).vertices.card ≤
      2*(c.X.card+1)+c.count*c.n*(c.X.card+4*c.n+22)+5*c.rows.length*c.k := by
  rw [b.size]
  exact size a

theorem lower {R : ℝ} (a : c.Good) (b : (c.graph f).Clean)
    (nz : ∃ g ∈ profiles c.X, Section c.X g) (u : c.Upper (profiles c.X) R)
    {h : Rank α} (v : Valid h (c.graph f).jobs) :
    2*(c.nodes.card:ℝ)-1-c.k-(c.N+R)/2^c.n ≤
      ((c.graph f).vertices.card:ℝ)-h (c.graph f).vertices := by
  obtain ⟨g,z,w⟩ := Lift.repair b.toOnGround v
  have p := converse a z u nz (fun y => ⟨g,y,rfl⟩)
  rw [b.size,Nat.cast_add]
  unfold Rate at p
  simp only [graph] at w ⊢
  linarith

theorem upper {R : ℝ} (b : (c.graph f).Clean)
    {g : Rank α} (v : Valid g c.jobs) (r : Rate c.n c.k c.N R ≤ g c.nodes) :
    ∃ h : Rank α, Valid h (c.graph f).jobs ∧
      ((c.graph f).vertices.card:ℝ)-h (c.graph f).vertices ≤
      2*(c.nodes.card:ℝ)-1-c.k-(c.N+R)/2^c.n := by
  refine ⟨b.rank g,b.forward v,?_⟩
  rw [b.size,b.total,Nat.cast_add]
  unfold Rate at r
  simp only [graph]
  linarith

end Program
end EntGraph
#print axioms EntGraph.Lift.Clean.size
#print axioms EntGraph.Program.size_graph
#print axioms EntGraph.Program.lower
#print axioms EntGraph.Program.upper
