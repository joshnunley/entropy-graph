import Share
import Repair

noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

structure Lift (α : Type) where
  M : Finset α
  old : Jobs α
  label : α × Finset α → α

namespace Lift
variable (l : Lift α)
def T (i : α) := (l.old.filter fun p => p.1 = i).image l.label
def vertices := l.M.biUnion l.T ∪ l.M
def main (i : α) := (i,l.T i)
def share (p : α × Finset α) := (l.label p,(l.T p.1).erase (l.label p) ∪ p.2)
def jobs := l.M.image l.main ∪ l.old.image l.share

structure OnGround : Prop where
  ground : ∀ p ∈ l.old, p.1 ∈ l.M ∧ p.2 ⊆ l.M
  demand : ∀ i ∈ l.M, ∃ p ∈ l.old, p.1 = i
  inject : Set.InjOn l.label l.old

variable {l} {h : Rank α}
theorem member {p : α × Finset α} (e : p ∈ l.old) : l.label p ∈ l.T p.1 :=
  mem_image.mpr ⟨p,mem_filter.mpr ⟨e,rfl⟩,rfl⟩

theorem defect (a : l.OnGround) (v : Valid h l.jobs)
    {p : α × Finset α} (e : p ∈ l.old) :
    h.cond {p.1} p.2 ≤ slack h l.M (l.T p.1) := by
  obtain ⟨x,b⟩ := a.ground _ e
  obtain ⟨m,s⟩ := valid_union.mp v
  exact share_price x b (member e) (m _ (mem_image_of_mem _ x)) (s _ (mem_image_of_mem _ e))

theorem count (a : l.OnGround) :
    ∑ j ∈ l.M, (l.T j).card = l.old.card := by
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=l.old) (t:=l.M)
    (fun p e => (a.ground p e).1)]
  exact sum_congr rfl fun _ _ => card_image_of_injOn (a.inject.mono (filter_subset _ _))

theorem repair (a : l.OnGround) (v : Valid h l.jobs) :
    ∃ g : Rank α, Valid g l.old ∧ h l.vertices ≤ l.old.card - (l.M.card:ℝ) + g l.M := by
  let d := fun i => slack h l.M (l.T i)
  have u : ∀ i ∈ l.M, 0 ≤ d i := by
    intro i hi
    obtain ⟨p,e,rfl⟩ := a.demand i hi
    exact (h.cpos _ _).trans (defect a v e)
  refine ⟨Envelope.fix h d l.M u,fun p e =>
    Envelope.recovers _ _ _ _ (a.ground _ e).2 (defect a v e),?_⟩
  have c : ∑ j ∈ l.M, (((l.T j).card:ℝ)-1) = l.old.card - (l.M.card:ℝ) := by
    rw [sum_sub_distrib,← Nat.cast_sum,count a]
    simp
  rw [← c]
  exact (share_total h l.M l.T).trans (add_le_add le_rfl (Envelope.total h d l.M u))

end Lift
end EntGraph
#print axioms EntGraph.Lift.defect
#print axioms EntGraph.Lift.count
#print axioms EntGraph.Lift.repair
