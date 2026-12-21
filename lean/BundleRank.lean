import BundleInsert

noncomputable section
open Finset
namespace EntGraph.Lift
variable {α : Type} [DecidableEq α]
variable {l : Lift α} (a : l.Clean) (h : Rank α)
include a

theorem Clean.bounds (A : Finset α) (x : α) :
    l.value h A ≤ l.value h (insert x A) ∧ l.value h (insert x A) ≤ l.value h A + 1 := by
  by_cases e : x ∈ A
  · simp [e]
  by_cases v : x ∈ l.pool
  · obtain ⟨i,w,t⟩ := mem_biUnion.mp v
    rw [a.on_share h w t e]
    split
    · have f := h.mono (subset_insert i (l.seen A))
      constructor <;> linarith [gain h (l.seen A) i]
    simp
  rw [away h v]
  have u : l.seen A ⊆ (insert x A ∩ l.M) ∪ l.full A :=
    union_subset_union (inter_subset_inter (subset_insert _ _) (Subset.refl _)) (Subset.refl _)
  have k : (insert x A ∩ l.M) ∪ l.full A ⊆ insert x (l.seen A) := by
    intro y
    simp [seen]
    tauto
  constructor <;> linarith [h.mono u,h.mono k,gain h (l.seen A) x]

theorem Clean.monotone : Monotone (l.value h) := by
  intro A B ab
  have e (S : Finset α) : l.value h A ≤ l.value h (S ∪ A) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S _ ih =>
      rw [insert_union]
      exact ih.trans (a.bounds h _ x).1
  simpa [union_eq_left.mpr ab] using e B

def Clean.rank : Rank α where
  val := l.value h
  zero := a.zero h
  mono := a.monotone h
  sub := sub l h
  unit x := by simpa [a.zero h] using (a.bounds h ∅ x).2

theorem Clean.total : a.rank h l.vertices = l.old.card - (l.M.card:ℝ) + h l.M := by
  have u : l.pool ⊆ l.vertices := subset_union_left
  have v : l.M ⊆ l.vertices := subset_union_right
  have w : l.full l.vertices = l.M := by
    refine Subset.antisymm (filter_subset _ _) ?_
    intro i e
    exact full_in.mpr ⟨e,fun x t => u (fill e t)⟩
  change l.value h _ = _
  rw [value,seen,w,inter_eq_right.mpr u,inter_eq_right.mpr v,union_idempotent,a.card]
  ring

end EntGraph.Lift
#print axioms EntGraph.Lift.Clean.bounds
#print axioms EntGraph.Lift.Clean.rank
#print axioms EntGraph.Lift.Clean.total
