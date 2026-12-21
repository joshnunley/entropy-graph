import Rows

noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

structure Branch (α : Type) where
  terms : List (Term α)
  pad : List (α × α)

def Rate (n k N : ℕ) (r : ℝ) := 1 + k + (N+r)/2^n

theorem strict_slope {P d n : ℕ} {x r : ℝ}
    (small : P+d < 2^n) (lb : -(d:ℝ) ≤ r) (cap : x ≤ 1) :
    x + (x*r+P*(1-x))/2^n ≤ 1 + r/2^n := by
  have a : (P:ℝ)+d < 2^n := by exact_mod_cast small
  have b := mul_nonneg (show 0 ≤ (2:ℝ)^n + r - P by linarith) (sub_nonneg.mpr cap)
  field_simp
  linarith

namespace Branch
open Rows
variable (q : Branch α) (X : Finset α) (n k N : ℕ)
def piece := (parts X n q.terms).join (padding q.pad)
def mark := Rows.mark q.terms

structure Good : Prop where
  term : ∀ t ∈ q.terms, t.Good X n
  shift : minus q.terms = N
  slope : plus q.terms + debit q.terms < 2^n
  size : 2*n*q.terms.length + q.pad.length = k

variable {q X n k N}
theorem Good.sound (a : q.Good X n k N) (h : Rank α) :
    (q.piece X n).Sound h X
      (k+(N+q.mark h+plus q.terms*(1-h X))/2^n) := by
  refine ((Rows.sound h a.term).join (Rows.pad X h q.pad)).raise (le_of_eq ?_)
  rw [a.shift,← a.size]
  unfold mark
  push_cast; ring

theorem Good.endpoint (a : q.Good X n k N) (h : Rank α) (g : Finset α → ℝ)
    (cap : h X ≤ 1) (z : g ∅ = 0) (e : ∀ A ⊆ X, 0 ≤ g A ∧ g A ≤ 1)
    (eq : ∀ A ⊆ X, h A = h X*g A)
    (v : Valid h (q.piece X n).jobs) :
    h X + h.cond (q.piece X n).data X ≤ Rate n k N (q.mark g) := by
  have s : ∀ t ∈ q.terms, t.set ⊆ X := fun t ht => (a.term _ ht).1
  have f := strict_slope a.slope (Rows.floor s g z e) cap
  have b := (a.sound h v).2
  unfold mark at b
  rw [Rows.ray s h g eq,add_assoc (N:ℝ),add_div] at b
  unfold Rate mark
  rw [add_div]
  linarith

end Branch
end EntGraph
#print axioms EntGraph.strict_slope
#print axioms EntGraph.Branch.Good.sound
#print axioms EntGraph.Branch.Good.endpoint
