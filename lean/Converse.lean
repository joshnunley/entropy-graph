import Program

/-! R is an upper bound on the normalized minimum, in units of the
cleared coefficients. Only values on subsets of c.X matter. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

def Section (X : Finset α) (g : Finset α → ℝ) : Prop :=
  g ∅ = 0 ∧ g X = 1 ∧ ∀ A ⊆ X, 0 ≤ g A ∧ g A ≤ 1

def scale (h : Rank α) (X A : Finset α) := h A / h X

theorem section_scale {h : Rank α} {X : Finset α} (p : 0 < h X) :
    Section X (scale h X) := by
  refine ⟨by simp [scale,h.zero],div_self p.ne',?_⟩
  intro A a
  exact ⟨div_nonneg (h.nn A) p.le,(div_le_one p).mpr (h.mono a)⟩

namespace Program
variable (c : Program α) (G : Set (Finset α → ℝ)) (R : ℝ)
def Upper := ∀ g ∈ G, Section c.X g → ∃ q ∈ c.rows, q.mark g ≤ R

variable {c G R} {h : Rank α}

theorem on_ray (a : c.Good) (v : Valid h c.jobs) (u : c.Upper G R)
    {g : Finset α → ℝ} (m : g ∈ G) (s : Section c.X g)
    (eq : ∀ A ⊆ c.X, h A = h c.X*g A) :
    h c.nodes ≤ Rate c.n c.k c.N R := by
  obtain ⟨q,b,w⟩ := u g m s
  refine (control a v b).trans (((a _ b).endpoint h g (joint_cap v) s.1 s.2.2 eq
    (row_valid v b)).trans ?_)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl w) (by positivity))

theorem converse (a : c.Good) (v : Valid h c.jobs) (u : c.Upper G R)
    (nz : ∃ g ∈ G, Section c.X g) (model : 0 < h c.X → scale h c.X ∈ G) :
    h c.nodes ≤ Rate c.n c.k c.N R := by
  rcases (h.nn c.X).eq_or_lt with e | e
  · obtain ⟨g,m,s⟩ := nz
    apply on_ray a v u m s
    intro A f
    rw [← e,zero_mul]
    exact le_antisymm ((h.mono f).trans_eq e.symm) (h.nn _)
  refine on_ray a v u (model e) (section_scale e) ?_
  intro A _
  exact (mul_div_cancel₀ _ e.ne').symm
end Program
end EntGraph
#print axioms EntGraph.section_scale
#print axioms EntGraph.Program.on_ray
#print axioms EntGraph.Program.converse
