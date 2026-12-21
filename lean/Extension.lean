import Principal

noncomputable section
open Finset
namespace EntGraph.Rank
variable {α : Type} [DecidableEq α]
variable (h : Rank α) (C : Finset α) (e : α)

def extend (A : Finset α) :=
  if e ∈ A then h.bump C (A.erase e) else h (A.erase e)

theorem sub_extend (A B : Finset α) :
    h.extend C e (A ∪ B) + h.extend C e (A ∩ B) ≤ h.extend C e A + h.extend C e B := by
  have u : (A ∪ B).erase e = A.erase e ∪ B.erase e := by ext; simp; tauto
  have i : (A ∩ B).erase e = A.erase e ∩ B.erase e := by ext; simp; tauto
  simp only [extend,mem_union,mem_inter,u,i]
  by_cases x : e ∈ A <;> by_cases y : e ∈ B <;>
    simp only [x,y,or_true,and_true,or_false,and_false,if_true,if_false]
  · exact h.both C _ _
  · exact h.mixed C _ _
  · rw [union_comm,inter_comm,add_comm (h _)]
    exact h.mixed C _ _
  exact h.sub _ _

def principal : Rank α where
  val := h.extend C e
  zero := by simp [extend,h.zero]
  mono := by
    intro A B ab
    have m : A.erase e ⊆ B.erase e := erase_subset_erase _ ab
    unfold extend
    by_cases x : e ∈ A
    · rw [if_pos x, if_pos (ab x)]
      exact min_le_min (add_le_add (h.mono m) le_rfl) (h.mono (union_subset_union m (Subset.refl _)))
    rw [if_neg x]
    split
    · exact (h.mono m).trans (h.low C _)
    exact h.mono m
  sub := h.sub_extend C e
  unit := by
    intro i
    by_cases v : e = i
    · subst i
      simp [extend,bump,h.zero]
    simpa [extend,v] using h.unit i

variable {C A : Finset α}
theorem old {i : α} (w : i ∉ A) : (h.principal C i) A = h A := by
  simp [principal,extend,w]

theorem fresh {i : α} (w : i ∉ A) : (h.principal C i) (insert i A) =
    min (h A+1) (h (A ∪ C)) := by
  simp [principal,extend,w,bump]

end EntGraph.Rank
#print axioms EntGraph.Rank.sub_extend
#print axioms EntGraph.Rank.principal
#print axioms EntGraph.Rank.old
#print axioms EntGraph.Rank.fresh
