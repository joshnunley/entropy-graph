import Supply

/-! Install a finite collection of capacity constraints. All data and
sides are in the old ground set, which can already carry the cycle. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]
structure Supply (α : Type) where
  data : Finset α
  side : Finset α
  help : Finset α

namespace Supply
def jobs (c : Supply α) := capacity c.data c.help c.side
def Fits (c : Supply α) (X : Finset α) (h : Rank α) :=
  c.data ∪ c.side ⊆ X ∧ Disjoint c.help X ∧ h.cond c.data c.side ≤ c.help.card

theorem install {X : Finset α} {h : Rank α} (cs : List (Supply α))
    (space : cs.Pairwise (fun c d => Disjoint c.help d.help))
    (a : ∀ c ∈ cs, c.Fits X h) :
    ∃ g : Rank α, (∀ S ⊆ X, g S = h S) ∧ (∀ c ∈ cs, Valid g c.jobs) := by
  induction cs with
  | nil => exact ⟨h,fun _ _ => rfl,by simp⟩
  | cons c cs ih =>
    obtain ⟨u,v,w⟩ := a c (by simp)
    obtain ⟨s,t⟩ := List.pairwise_cons.mp space
    obtain ⟨g,old,rest⟩ := ih t (fun d hd => a d (by simp [hd]))
    have charge : g.cond c.data c.side ≤ c.help.card := by
      unfold Rank.cond
      rw [old _ u,old _ (Subset.trans subset_union_right u)]
      exact w
    obtain ⟨f,keep,valid⟩ := g.supply (v.mono_right u) charge
    refine ⟨f,fun S hS => (keep _ (v.mono_right hS)).trans (old _ hS),
      List.forall_mem_cons.mpr ⟨valid,?_⟩⟩
    intro d hd
    obtain ⟨y,_,_⟩ := a d (by simp [hd])
    have p := v.mono_right y
    have q := s d hd
    have both := disjoint_union_right.mpr (And.intro q p)
    have m := disjoint_union_right.mpr (And.intro q
      (p.mono_right (show d.side ⊆ d.data ∪ d.side from subset_union_right)))
    have l : Disjoint c.help (d.data ∪ (d.help ∪ d.side)) := by
      rw [← union_assoc,union_comm d.data d.help,union_assoc]
      exact both
    rw [jobs,valid_capacity]
    unfold Rank.Gets Rank.cond
    rw [keep _ both,keep _ p,keep _ l,keep _ m]
    exact valid_capacity.mp (rest d hd)

end Supply
end EntGraph
#print axioms EntGraph.Supply.install
