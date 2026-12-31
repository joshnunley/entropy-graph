import Storage
import Factorial
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Data.Fintype.Pi

/-! Tables of words of one joint type. Outcome s occurs a s times.
The states are the permutations of the occurrences, so all classes on a
set of coordinates have the same number of states. -/
noncomputable section
open Finset Filter Topology
namespace EntGraph
variable {α S A : Type}

abbrev Slots (a : S → ℕ) := Σ s, Fin (a s)

def table (a : S → ℕ) (c : α → S → A) (b : α) (σ : Equiv.Perm (Slots a)) : Slots a → A :=
  fun i => c b (σ i).1

theorem table_agree {a : S → ℕ} {c : α → S → A} {B : Finset α} {σ τ : Equiv.Perm (Slots a)} :
    Agree (table a c) B σ τ ↔ ∀ i, Agree c B (σ i).1 (τ i).1 :=
  ⟨fun h i b w => congrFun (h b w) i,fun h b w => funext fun i => h i b w⟩

theorem table_obeys {a : S → ℕ} {c : α → S → A} {J : Jobs α} (o : Obeys J c) :
    Obeys J (table a c) := by
  intro q hq σ τ h
  exact funext fun i => o q hq _ _ (table_agree.mp h i)

variable [Fintype S]

open scoped Classical in
def load (a : S → ℕ) (c : α → S → A) (B : Finset α) (x : B → A) : ℕ :=
  ∑ s with word B c s = x, a s

open scoped Classical in
def height [Fintype A] (a : S → ℕ) (c : α → S → A) (B : Finset α) : ℕ :=
  ∏ x : B → A, (load a c B x).factorial

variable [Fintype A]

theorem slots_card (a : S → ℕ) : Fintype.card (Slots a) = ∑ s, a s := by simp

open scoped Classical in
theorem load_total (a : S → ℕ) (c : α → S → A) (B : Finset α) :
    ∑ x, load a c B x = ∑ s, a s := by
  classical
  unfold load
  exact sum_fiberwise univ (word B c) a

theorem table_atom [DecidableEq S] (a : S → ℕ) (c : α → S → A) (B : Finset α)
    (σ : Equiv.Perm (Slots a)) :
    (atom (table a c) B σ).card = height a c B := by
  classical
  let f : Slots a → (B → A) := fun i => word B c i.1
  have e : (atom (table a c) B σ).card = Fintype.card {g : Equiv.Perm (Slots a) // f ∘ g = f} := by
    rw [Fintype.card_subtype]
    refine card_bij (fun τ _ => τ * σ⁻¹) ?_ ?_ ?_
    · intro τ h
      refine mem_filter.mpr ⟨mem_univ _,funext fun i => ?_⟩
      have := table_agree.mp (mem_atom.mp h) (σ⁻¹ i)
      rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at this
      exact (word_eq.mpr this).symm
    · intro x _ y _ h
      exact mul_right_cancel h
    intro g h
    refine ⟨g * σ,mem_atom.mpr (table_agree.mpr fun i => ?_),by simp⟩
    exact (word_eq.mp (congrFun (mem_filter.mp h).2 (σ i))).symm
  rw [e,DomMulAct.stabilizer_card]
  unfold height
  refine prod_congr rfl fun x _ => ?_
  congr 1
  rw [Fintype.card_subtype]
  have := card_eq_sum_card_fiberwise (s:=univ.filter fun i : Slots a => f i = x)
    (t:=univ.filter fun s => word B c s = x) (f:=Sigma.fst) (by
      intro i hi
      simpa [f] using hi)
  rw [this,load]
  refine sum_congr rfl fun s hs => ?_
  have w := (mem_filter.mp hs).2
  rw [← Fintype.card_fin (a s),← card_univ]
  symm
  refine card_bij (fun k _ => (⟨s,k⟩ : Slots a)) ?_ ?_ ?_
  · intro k _
    simp [f,w]
  · intro k _ l _ h
    simpa using h
  rintro ⟨r,k⟩ h
  obtain rfl : r = s := (mem_filter.mp h).2
  exact ⟨k,mem_univ _,rfl⟩

/-- Entropy as a sum over values. -/
theorem ent_values (p : S → ℝ) (c : α → S → A) (B : Finset α) : open scoped Classical in
    ent p c B = ∑ x : B → A, Real.negMulLog (∑ s with word B c s = x, p s) := by
  classical
  unfold ent
  rw [← sum_fiberwise univ (word B c),← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Real.negMulLog,neg_mul,sum_mul]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have w := (mem_filter.mp hs).2
  congr 2
  unfold mass
  congr 1
  ext y
  rw [mem_atom,mem_filter,← word_eq,w]
  simp [eq_comm]

def part (p : S → ℝ) (n : ℕ) (s : S) : ℕ := ⌊p s * n⌋₊

theorem part_le {p : S → ℝ} (l : Law p) (n : ℕ) : ∑ s, part p n s ≤ n := by
  have h : ((∑ s, part p n s : ℕ):ℝ) ≤ n := by
    push_cast
    refine (sum_le_sum fun s _ => Nat.floor_le (mul_nonneg (l.nn s) n.cast_nonneg)).trans ?_
    rw [← sum_mul,l.one,one_mul]
  exact_mod_cast h

def logHeight (p : S → ℝ) (c : α → S → A) (B : Finset α) (n : ℕ) : ℝ :=
  Real.log (∑ s, part p n s).factorial - Real.log (height (part p n) c B)

open scoped Classical in
theorem logHeight_eq (p : S → ℝ) (c : α → S → A) (B : Finset α) {n : ℕ} (hn : 0 < n) :
    logHeight p c B n / n =
      ∑ x, Real.negMulLog ((load (part p n) c B x : ℝ)/n)
        - Real.negMulLog (((∑ s, part p n s : ℕ):ℝ)/n)
        + (slip (∑ s, part p n s) / n - ∑ x, slip (load (part p n) c B x) / n) := by
  have k : (0:ℝ) < n := by exact_mod_cast hn
  have q (a : ℕ) : Real.log a.factorial / n = slip a / n - Real.negMulLog ((a:ℝ)/n) +
      (a:ℝ)/n * (Real.log n - 1) := by
    unfold slip Real.negMulLog
    rcases Nat.eq_zero_or_pos a with rfl | p
    · simp
    have : (0:ℝ) < a := by exact_mod_cast p
    rw [Real.log_div this.ne' k.ne']
    field_simp
    ring
  unfold logHeight height
  rw [Nat.cast_prod,Real.log_prod (fun x _ => by positivity),sub_div,sum_div,q]
  simp_rw [q]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul]
  have t : ∑ x, (load (part p n) c B x : ℝ)/n = ((∑ s, part p n s : ℕ):ℝ)/n := by
    rw [← sum_div,← load_total (part p n) c B,Nat.cast_sum]
  rw [t]
  ring

theorem slip_small {f : ℕ → ℕ} (h : ∀ n, f n ≤ n) :
    Tendsto (fun n : ℕ => slip (f n) / n) atTop (𝓝 0) := by
  have up : Tendsto (fun n : ℕ => (Real.log n + 1) / n) atTop (𝓝 0) := by
    have a : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
      have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
      exact this
    have b := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
    simpa [add_div] using a.add b
  refine squeeze_zero (fun n => div_nonneg (slip_nn _) n.cast_nonneg) (fun n => ?_) up
  refine div_le_div_of_nonneg_right ((slip_le _).trans (add_le_add ?_ le_rfl)) n.cast_nonneg
  rcases Nat.eq_zero_or_pos (f n) with z | z
  · rw [z]
    simpa using Real.log_natCast_nonneg n
  exact Real.log_le_log (by exact_mod_cast z) (by exact_mod_cast h n)

theorem part_limit {p : S → ℝ} (l : Law p) (s : S) :
    Tendsto (fun n : ℕ => (part p n s : ℝ)/n) atTop (𝓝 (p s)) :=
  (tendsto_nat_floor_mul_div_atTop (l.nn s)).comp tendsto_natCast_atTop_atTop

/-- The logarithm of the number of words on B, per letter, tends to the entropy of B. -/
theorem height_limit {p : S → ℝ} (l : Law p) (c : α → S → A) (B : Finset α) :
    Tendsto (fun n : ℕ => logHeight p c B n / n) atTop (𝓝 (ent p c B)) := by
  classical
  have total : Tendsto (fun n : ℕ => ((∑ s, part p n s : ℕ):ℝ)/n) atTop (𝓝 1) := by
    have := tendsto_finsetSum univ fun s (_ : s ∈ univ) => part_limit l s
    rw [l.one] at this
    refine this.congr fun n => ?_
    rw [Nat.cast_sum,sum_div]
  have each (x : B → A) : Tendsto (fun n : ℕ => (load (part p n) c B x : ℝ)/n) atTop
      (𝓝 (∑ s with word B c s = x, p s)) := by
    refine (tendsto_finsetSum _ fun s _ => part_limit l s).congr fun n => ?_
    rw [load,Nat.cast_sum,sum_div]
  have lead := (tendsto_finsetSum univ fun x (_ : x ∈ univ) =>
    (Real.continuous_negMulLog.tendsto _).comp (each x)).sub
      ((Real.continuous_negMulLog.tendsto _).comp total)
  have err := (slip_small fun n => part_le l n).sub (tendsto_finsetSum univ
    fun x (_ : x ∈ (univ : Finset (B → A))) => slip_small (f:=fun n => load (part p n) c B x)
      fun n => ((single_le_sum (f:=load (part p n) c B) (fun _ _ => Nat.zero_le _)
        (mem_univ x)).trans_eq (load_total _ _ _)).trans (part_le l n))
  have all := lead.add err
  simp only [sum_const_zero,sub_zero,add_zero,Real.negMulLog_one] at all
  rw [ent_values]
  refine all.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [logHeight_eq p c B hn]
  rfl

end EntGraph
#print axioms EntGraph.table_atom
#print axioms EntGraph.height_limit
