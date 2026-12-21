import Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-! Monotone envelope of a polymatroid minus a modular charge.
Ignore coordinates outside the finite active set M. -/
noncomputable section
open Finset
namespace EntGraph.Envelope
variable {α : Type} [DecidableEq α]
variable (h : Rank α) (d : α → ℝ) (M A : Finset α)
def cost (S : Finset α) := h S - ∑ i ∈ S, d i

theorem best : ∃ S ⊆ M, A ∩ M ⊆ S ∧
    ∀ T ⊆ M, A ∩ M ⊆ T → cost h d S ≤ cost h d T := by
  let F := M.powerset.filter (fun S => A ∩ M ⊆ S)
  have ne : F.Nonempty := ⟨M,mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),inter_subset_right⟩⟩
  obtain ⟨S,p,r⟩ := F.exists_min_image (cost h d) ne
  obtain ⟨a,b⟩ := mem_filter.mp p
  exact ⟨S,mem_powerset.mp a,b,fun T t u => r T (mem_filter.mpr ⟨mem_powerset.mpr t,u⟩)⟩

def pick := (best h d M A).choose
def val := cost h d (pick h d M A)

theorem spec : pick h d M A ⊆ M ∧ A ∩ M ⊆ pick h d M A ∧
    ∀ T ⊆ M, A ∩ M ⊆ T → val h d M A ≤ cost h d T := (best h d M A).choose_spec

theorem increasing : Monotone (val h d M) := by
  intro S T st
  exact (spec h d M S).2.2 _ (spec h d M T).1
    ((inter_subset_inter st (Subset.refl _)).trans (spec h d M T).2.1)

theorem sub (B : Finset α) :
    val h d M (A ∪ B)+val h d M (A ∩ B) ≤ val h d M A + val h d M B := by
  let S := pick h d M A
  let T := pick h d M B
  obtain ⟨s,x,_⟩ := spec h d M A
  obtain ⟨t,y,_⟩ := spec h d M B
  have u : (A ∪ B) ∩ M ⊆ S ∪ T := by
    rw [show (A ∪ B) ∩ M = (A ∩ M) ∪ (B ∩ M) by ext; simp; tauto]
    exact union_subset_union x y
  have i : (A ∩ B) ∩ M ⊆ S ∩ T :=
    subset_inter ((inter_subset_inter inter_subset_left (Subset.refl M)).trans x)
      ((inter_subset_inter inter_subset_right (Subset.refl M)).trans y)
  refine (add_le_add ((spec h d M _).2.2 _ (union_subset s t) u)
    ((spec h d M _).2.2 _ (inter_subset_left.trans s) i)).trans ?_
  change cost h d (S ∪ T) + cost h d (S ∩ T) ≤ cost h d S + cost h d T
  unfold cost
  linarith [h.sub S T,sum_union_inter (s₁:=S) (s₂:=T) (f:=d)]

end EntGraph.Envelope
#print axioms EntGraph.Envelope.best
#print axioms EntGraph.Envelope.increasing
#print axioms EntGraph.Envelope.sub
