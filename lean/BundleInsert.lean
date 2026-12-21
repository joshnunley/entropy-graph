import BundleSub

noncomputable section
open Finset
namespace EntGraph.Lift
variable {α : Type} [DecidableEq α]
variable {l : Lift α} {A : Finset α} {x i : α}

theorem more {j : α} (u : j ∈ l.full (insert x A)) (no : j ∉ l.full A) :
    x ∈ l.T j := by
  obtain ⟨w,r⟩ := full_in.mp u
  by_contra f
  apply no
  refine full_in.mpr ⟨w,fun y q => (mem_insert.mp (r q)).resolve_left ?_⟩
  exact fun eq => f (eq ▸ q)

theorem away (h : Rank α) (z : x ∉ l.pool) (A : Finset α) :
    l.value h (insert x A) = l.value h A +
      (h ((insert x A ∩ l.M) ∪ l.full A) - h (l.seen A)) := by
  have f : l.full (insert x A) = l.full A := by
    refine Subset.antisymm ?_ (full_mono (subset_insert _ _))
    intro j u
    exact by_contra fun d => z (fill (full_in.mp u).1 (more u d))
  have e : insert x A ∩ l.pool = A ∩ l.pool := by ext; simp; grind
  unfold value
  rw [e,show l.seen (insert x A) = (insert x A ∩ l.M) ∪ l.full A by rw [seen,f],f]
  ring

theorem Clean.on_share (a : l.Clean) (h : Rank α) (w : i ∈ l.M) (t : x ∈ l.T i)
    (z : x ∉ A) : l.value h (insert x A) = l.value h A +
      if l.T i ⊆ insert x A then h (insert i (l.seen A))-h (l.seen A) else 1 := by
  have v := fill w t
  have p : x ∉ l.M := disjoint_left.mp a.fresh v
  have y : insert x A ∩ l.M = A ∩ l.M := by ext; simp; grind
  have eq : insert x A ∩ l.pool = insert x (A ∩ l.pool) := by ext; simp; grind
  have r : l.full (insert x A) ⊆ insert i (l.full A) := by
    intro j u
    by_cases b : j ∈ l.full A
    · exact mem_insert_of_mem b
    exact mem_insert.mpr (Or.inl (a.unique (more u b) t))
  have k : l.full A ⊆ l.full (insert x A) := full_mono (subset_insert _ _)
  unfold value seen
  rw [eq,card_insert_of_notMem (by simp [z]),Nat.cast_add,Nat.cast_one,y]
  split
  · rename_i new
    have no : i ∉ l.full A := fun b => z ((full_in.mp b).2 t)
    rw [Subset.antisymm r (insert_subset (full_in.mpr ⟨w,new⟩) k),
      card_insert_of_notMem no,Nat.cast_add,Nat.cast_one,union_insert]
    ring
  rename_i no
  have f : l.full (insert x A) = l.full A := by
    refine Subset.antisymm ?_ k
    intro j u
    exact (mem_insert.mp (r u)).resolve_left fun eq => no ((full_in.mp (eq ▸ u)).2)
  rw [f]; ring

end EntGraph.Lift
#print axioms EntGraph.Lift.away
#print axioms EntGraph.Lift.Clean.on_share
