import Term

/-! A real allocation follows the same bit recursion as Wire.word.
The proof records all three capacity checks at each halving. -/
noncomputable section
namespace EntGraph

def Lengths (ws : List ℝ) := ∀ x ∈ ws, 0 ≤ x ∧ x ≤ 1

inductive Allocation (u : ℝ) : ℕ → ℕ → List ℝ → Prop
  | nil : Allocation u 0 0 []
  | step {n c : ℕ} {ws : List ℝ} (prev : Allocation u n c ws)
      (b : Bool) (y z w : ℝ)
      (wide : (ws ++ (if b then [u] else [])).sum + y + z ≤ 2*(n:ℝ)+2)
      (left : y+w ≤ 1) (right : z+w ≤ 1) :
      Allocation u (n+1) (c+(if b then 2^n else 0))
        (ws ++ (if b then [u] else []) ++ [y,z,w])

def Achieve (u : ℝ) (n c : ℕ) := ∃ ws : List ℝ, Allocation u n c ws ∧ Lengths ws ∧
  ws.sum = 2*n+(c:ℝ)/2^n*u

variable {u : ℝ} {n c : ℕ}
theorem Achieve.step (a : Achieve u n c) (p : 0 ≤ u) (q : u ≤ 1)
    (m : c < 2^n) (b : Bool) : Achieve u (n+1) (c+(if b then 2^n else 0)) := by
  obtain ⟨ws,prev,len,e⟩ := a
  let v := (c:ℝ)/2^n*u
  have low : 0 ≤ v := by unfold v; positivity
  have top : v ≤ 1 := by
    have r : (c:ℝ) ≤ 2^n := by exact_mod_cast m.le
    exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr r) p).trans
      (by simpa using q)
  let T := ws ++ (if b then [u] else [])
  let t := v+(if b then u else 0)
  have ht : 0 ≤ t ∧ t ≤ 2 := by unfold t; split <;> constructor <;> linarith
  have sg : T.sum = 2*n+t := by
    unfold T t v; cases b <;> simp [e,add_assoc]
  have z : Lengths T := by
    unfold T
    cases b
    · simpa using len
    intro x r
    simp at r
    rcases r with r | rfl
    · exact len x r
    exact ⟨p,q⟩
  let w := t/2
  have f : 0 ≤ w ∧ w ≤ 1 := by unfold w; constructor <;> linarith [ht.1,ht.2]
  refine ⟨T ++ [1-w,1-w,w],Allocation.step prev b (1-w) (1-w) w
    (by change T.sum+_+_ ≤ _; unfold w; linarith) (by linarith) (by linarith),?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with r | r
    · exact z x r
    simp at r
    rcases r with rfl | rfl <;> constructor <;> linarith [f.1,f.2]
  rw [List.sum_append,sg]
  unfold w t v
  cases b <;> simp [pow_succ] <;> field_simp <;> ring

theorem achieve (p : 0 ≤ u) (q : u ≤ 1) (small : c < 2^n) : Achieve u n c := by
  induction n generalizing c with
  | zero =>
    rw [pow_zero] at small
    obtain rfl : c = 0 := by omega
    exact ⟨[],.nil,by simp [Lengths],by simp⟩
  | succ n ih =>
    rw [pow_succ] at small
    by_cases b : 2^n ≤ c
    · have r : c-2^n < 2^n := by omega
      simpa [Nat.sub_add_cancel b] using (ih r).step p q r true
    have r : c < 2^n := by omega
    simpa using (ih r).step p q r false

end EntGraph
#print axioms EntGraph.Achieve.step
#print axioms EntGraph.achieve
