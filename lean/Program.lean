import Branch
import Cycle

/-! The generated storage instance and its branchwise upper bound.
Use finite sets of requests (identical known sets need only one decoder). -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

structure Program (α : Type) where
  X : Finset α
  joint : α
  n : ℕ
  k : ℕ
  N : ℕ
  first : Branch α
  rest : List (Branch α)

namespace Program
variable (c : Program α)
def rows := c.first :: c.rest
def allParts := c.rows.map fun q => q.piece c.X c.n
def firstPart := c.first.piece c.X c.n
def later := c.rest.map fun q => q.piece c.X c.n
def core := pack c.allParts
def nodes := c.core.aux ∪ (c.core.data ∪ c.X) ∪ {c.joint}
def jobs := capacity c.X {c.joint} ∅ ∪ c.core.jobs ∪
  path c.firstPart.data c.firstPart.data c.later
def Good := ∀ q ∈ c.rows, q.Good c.X c.n c.k c.N
variable {c} {h : Rank α}

theorem joint_cap (v : Valid h c.jobs) : h c.X ≤ 1 := by
  simpa using plain (valid_union.mp (valid_union.mp v).1).1

theorem included {q : Branch α} (b : q ∈ c.rows) :
    q.piece c.X c.n ∈ c.allParts :=
  List.mem_map.mpr ⟨q,b,rfl⟩

theorem row_valid (v : Valid h c.jobs) {q : Branch α} (b : q ∈ c.rows) :
    Valid h (q.piece c.X c.n).jobs :=
  valid_pack.mp (valid_union.mp (valid_union.mp v).1).2 _ (included b)

theorem control (a : c.Good) (v : Valid h c.jobs) {q : Branch α} (b : q ∈ c.rows) :
    h c.nodes ≤ h c.X + h.cond (q.piece c.X c.n).data c.X := by
  have z := (valid_capacity.mp (valid_union.mp (valid_union.mp v).1).1).1
  rw [union_empty] at z
  have w : h.Gets c.core.aux (c.core.data ∪ c.X) := by
    apply aux_pack
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact ((a _ hr).sound h (row_valid v hr)).1
  have d : h.Gets c.core.data (q.piece c.X c.n).data :=
    circulate (valid_union.mp v).2 _ (included b)
  have e := (d.grow (show (q.piece c.X c.n).data ⊆ (q.piece c.X c.n).data ∪ c.X
    from subset_union_left)).pair (Rank.gets subset_union_right)
  have res := (((w.trans e).pair e).pair (z.grow subset_union_right)).rank
  rw [Rank.cond,add_sub_cancel]
  exact res

end Program
end EntGraph
#print axioms EntGraph.Program.joint_cap
#print axioms EntGraph.Program.row_valid
#print axioms EntGraph.Program.control
