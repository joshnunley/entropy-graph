import Extension
import Request

/-! Realize a whole conditional capacity by adjoining fresh helpers. -/
noncomputable section
open Finset
namespace EntGraph.Rank
variable {α : Type} [DecidableEq α]
variable (h : Rank α) {A B C T : Finset α}

theorem principal_many (bc : B ⊆ C) (freshness : Disjoint T C) :
    ∃ g : Rank α, (∀ S, Disjoint T S → g S = h S) ∧
      g (T ∪ C) = h C ∧ g (T ∪ B) = min (h B + T.card) (h C) := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨h,fun _ _ => rfl,by simp,by simp [min_eq_left (h.mono bc)]⟩
  | @insert i T ni ih =>
    obtain ⟨nc,dt⟩ := disjoint_insert_left.mp freshness
    obtain ⟨g,keep,all,part⟩ := ih dt
    have nb : i ∉ B := fun x => nc (bc x)
    refine ⟨g.principal C i,?_,?_,?_⟩
    · intro S d
      obtain ⟨x,y⟩ := disjoint_insert_left.mp d
      exact (g.old x).trans (keep S y)
    · rw [insert_union, g.fresh (by simp [ni,nc]),union_assoc,union_idempotent,all]
      exact min_eq_right (by linarith)
    rw [insert_union,g.fresh (by simp [ni,nb]),union_assoc,union_eq_right.mpr bc,all,
      part,card_insert_of_notMem ni,Nat.cast_add,Nat.cast_one,← min_add_add_right,
      min_assoc,min_eq_right (show h C ≤ h C+1 by linarith),add_assoc]

theorem supply (freshness : Disjoint T (A ∪ B)) (cost : h.cond A B ≤ T.card) :
    ∃ g : Rank α, (∀ S, Disjoint T S → g S = h S) ∧ Valid g (capacity A T B) := by
  obtain ⟨g,keep,all,part⟩ := h.principal_many subset_union_right freshness
  unfold cond at cost
  rw [min_eq_right (by linarith)] at part
  refine ⟨g,keep,valid_capacity.mpr ⟨?_,?_⟩⟩
  · unfold Gets cond
    rw [all,keep _ freshness,sub_self]
  unfold Gets cond
  rw [← union_assoc,union_comm A T,union_assoc,all,part,sub_self]

end EntGraph.Rank
#print axioms EntGraph.Rank.principal_many
#print axioms EntGraph.Rank.supply
