import Closure

/-! A field-dependent optimizer is allowed. Every approximating
profile comes from one family member, for all branches together. -/
noncomputable section
open Set
namespace EntGraph
variable {α ι : Type}
def Cuts (rs : List (Branch α)) (X : Finset α) (K : Set (Table α)) (r : ℝ) :=
  ∀ g ∈ K, g X = 1 → ∃ q ∈ rs, q.mark g ≤ r

theorem varying (rs : List (Branch α)) (X : Finset α) (K : ι → Set (Table α))
    (scale : ∀ i, ∀ f ∈ K i, 0 < f X → norm X f ∈ K i) (r : ℝ) :
    Cuts rs X (closure (⋃ i, K i)) r ↔ ∀ i, Cuts rs X (K i) r := by
  constructor
  · intro a i g m
    exact a g (subset_closure (mem_iUnion.mpr ⟨i,m⟩))
  intro a g m one
  have res : ∀ f ∈ ⋃ i, K i, 0 < f X → norm X f ∈ ⋃ i, K i := by
    intro f e b
    obtain ⟨i,y⟩ := mem_iUnion.mp e
    exact mem_iUnion.mpr ⟨i,scale i f y b⟩
  have sub : {h ∈ ⋃ i, K i | h X = 1} ⊆ {h | ∃ q ∈ rs, q.mark h ≤ r} := by
    rintro h ⟨e,b⟩
    obtain ⟨i,y⟩ := mem_iUnion.mp e
    exact a i h y b
  exact closure_minimal sub (threshold_closed rs r) (dense_section X res m one)

end EntGraph
#print axioms EntGraph.varying
