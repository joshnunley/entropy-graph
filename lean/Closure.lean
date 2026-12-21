import Converse
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.RealVectorSpace

/-! Normalizing at a positive total commutes with taking limits near
total one. No convexity or algebra on the family indices is used. -/
noncomputable section
open Finset Filter Topology
namespace EntGraph
variable {α : Type}
abbrev Table (α : Type) := Finset α → ℝ

def norm (X : Finset α) (h : Table α) : Table α := fun A => h A/h X

theorem dense_section (X : Finset α) {K : Set (Table α)}
    (closed_scale : ∀ f ∈ K, 0 < f X → norm X f ∈ K)
    {g : Table α} (e : g ∈ closure K) (one : g X = 1) :
    g ∈ closure {h ∈ K | h X = 1} := by
  have cont : ContinuousAt (norm X) g := by
    exact continuousAt_pi.mpr fun A =>
      (continuous_apply A).continuousAt.div (continuous_apply X).continuousAt (by simp [one])
  have fix : norm X g = g := by ext; simp [norm,one]
  have pos : ∀ᶠ h in 𝓝 g, 0 < h X :=
    (continuous_apply X).continuousAt.eventually (lt_mem_nhds (by simp [one]))
  have fr := (mem_closure_iff_frequently.mp e).and_eventually pos
  have near : ∃ᶠ h in 𝓝 g, norm X h ∈ {u ∈ K | u X = 1} :=
    fr.mono fun h w => ⟨closed_scale h w.1 w.2,div_self w.2.ne'⟩
  rw [mem_closure_iff_frequently]
  intro bad
  exact near (cont.eventually (by rw [fix]; exact bad))

theorem mark_cont (q : Branch α) : Continuous q.mark := by
  have a (ts : List (Term α)) : Continuous (Rows.mark ts) := by
    induction ts with
    | nil =>
      change Continuous (fun _ : Table α => (0:ℝ))
      exact continuous_const
    | cons t ts ih =>
      have v : Continuous (fun g : Table α => t.value g) := by
        unfold Term.value; by_cases b : t.pos = true
        · simp only [b,if_true]
          exact continuous_const.mul (continuous_apply _)
        simp [b]
        exact (continuous_const.mul (continuous_apply _)).neg
      change Continuous (fun g => t.value g+Rows.mark ts g)
      exact v.add ih
  exact a _

theorem threshold_closed (rs : List (Branch α)) (R : ℝ) :
    IsClosed {g : Table α | ∃ q ∈ rs, q.mark g ≤ R} := by
  induction rs with
  | nil => simp
  | cons q rs ih =>
    rw [show {g : Table α | ∃ p ∈ q::rs, p.mark g ≤ R} =
        {g | q.mark g ≤ R} ∪ {g | ∃ p ∈ rs, p.mark g ≤ R} by ext; simp]
    exact (isClosed_le (mark_cont q) continuous_const).union ih

end EntGraph
#print axioms EntGraph.dense_section
#print axioms EntGraph.mark_cont
#print axioms EntGraph.threshold_closed
