import Amounts
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace EntGraph

def slots (t : ℕ) (ws : List ℝ) := ws.map fun x => ⌊(t:ℝ)*x⌋₊

theorem rounding (t : ℕ) (ws : List ℝ) :
    t*ws.sum ≤ ((slots t ws).sum:ℝ)+ws.length := by
  induction ws with
  | nil => simp [slots]
  | cons x xs ih =>
    have m := Nat.lt_floor_add_one ((t:ℝ)*x)
    rw [show slots t (x::xs) = ⌊t*x⌋₊ :: slots t xs from rfl,
      List.sum_cons,List.sum_cons,List.length_cons]
    simp only [Nat.cast_add,Nat.cast_one]
    linarith

theorem fits_slots (t : ℕ) (ws : List ℝ) (a : Lengths ws) :
    ((slots t ws).sum:ℝ) ≤ t*ws.sum := by
  induction ws with
  | nil => simp [slots]
  | cons x xs ih =>
    have m := Nat.floor_le (mul_nonneg (Nat.cast_nonneg t) (a x (by simp)).1)
    rw [show slots t (x::xs) = ⌊t*x⌋₊ :: slots t xs from rfl,
      List.sum_cons,List.sum_cons,Nat.cast_add,mul_add]
    exact add_le_add m (ih fun y hy => a _ (by simp [hy]))

def clip : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::xs,w => min x w :: clip xs (w-x)

theorem clip_prefix (xs : List ℕ) (w : ℕ) : List.Forall₂ (· ≤ ·) (clip xs w) xs ∧
    (clip xs w).sum = min xs.sum w := by
  induction xs generalizing w with
  | nil => simp [clip]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := ih (w-x)
    rw [clip,List.sum_cons,List.sum_cons,v]
    exact ⟨.cons (min_le_left _ _) u,by omega⟩

variable {α : Type} [DecidableEq α] {h : Rank α} {X : Finset α}
  {n k N : ℕ} {q : Branch α}

theorem Branch.Good.string (a : q.Good X n k N) (cap : h X ≤ 1) (t : ℕ) :
    ∃ ws, Plan h X n q ws ∧
      (t:ℝ)*(k+(N+q.mark h+Rows.plus q.terms*(1-h X))/2^n) ≤
        ((slots t ws).sum:ℝ)+ws.length ∧
      ∀ w ≤ (slots t ws).sum, List.Forall₂ (· ≤ ·) (clip (slots t ws) w) (slots t ws) ∧
        (clip (slots t ws) w).sum = w := by
  obtain ⟨ws,p,e⟩ := a.plan cap
  refine ⟨ws,p,e ▸ rounding t ws,?_⟩
  intro w u
  simpa [min_eq_right u] using clip_prefix (slots t ws) w

end EntGraph
#print axioms EntGraph.rounding
#print axioms EntGraph.fits_slots
#print axioms EntGraph.clip_prefix
#print axioms EntGraph.Branch.Good.string
