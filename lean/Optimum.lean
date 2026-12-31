import Place
import Converse
import Profiles
import Receivers

/-! The storage bound of the compiled program for an arbitrary family of
profiles, and the limit argument for its attainment. -/
noncomputable section
open Finset Filter Topology
namespace EntGraph
open Node

/-- An integer form on a profile of the sites. -/
def whole {V : Type} (c : Finset V →₀ ℤ) (h : Table V) : ℝ := ∑ A ∈ c.support, (c A : ℝ) * h A

theorem whole_cont {V : Type} (c : Finset V →₀ ℤ) : Continuous (whole c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} {c : Fin (m+1) → Finset V →₀ ℤ}

/-- Every feasible rank function of the program obeys the bound, if its base profile is in K. -/
theorem value_le {K : Set (Table V)} (poly : K ⊆ polymatroids V) (ne : (unit K).Nonempty) {R : ℝ}
    (hR : ∀ k ∈ unit K, ∃ i, whole (c i) k ≤ R) {h : Rank (Node V (Fin (m+1)))}
    (v : Valid h (program c).jobs)
    (model : 0 < h (sites univ) → (fun A => h (sites A) / h (sites univ)) ∈ K) :
    h (program c).nodes ≤ Rate (bits c) (cap c) (top c) R := by
  refine Program.converse (G:={g | (fun A => g (sites A)) ∈ K}) (program_good c) v ?_ ?_ model
  · intro g hg sec
    obtain ⟨i,hi⟩ := hR _ ⟨hg,sec.2.1⟩
    refine ⟨_,(mem_rows c).mpr ⟨i,rfl⟩,?_⟩
    rw [branch_mark i g sec.1]
    exact hi
  obtain ⟨k,hk,one⟩ := ne
  obtain ⟨z,mo,_⟩ := poly hk
  let g : Finset (Node V (Fin (m+1))) → ℝ := fun C => k (univ.filter fun v => .site v ∈ C)
  have e (A : Finset V) : g (sites A) = k A := by
    change k (univ.filter fun v => .site v ∈ sites A) = k A
    congr 1
    ext v
    simp [mem_sites]
  refine ⟨g,?_,?_,?_,?_⟩
  · change (fun A => g (sites A)) ∈ K
    simp only [e]
    exact hk
  · simp [g,z]
  · exact (e univ).trans one
  intro C _
  exact ⟨z ▸ mo (empty_subset _),(mo (subset_univ _)).trans one.le⟩

/-- Base ranks that can be used at width t to reach every layout, with values at most y. -/
def Usable (c : Fin (m+1) → Finset V →₀ ℤ) (y : ℝ) (T : ℕ) : Set (Table V) :=
  {f | ∃ (t : ℕ) (g : Rank (Node V (Fin (m+1)))), T ≤ t ∧ (∀ A, g (sites A) = f A) ∧
    g (sites univ) ≤ 1 ∧ ∀ (w : ℕ) (P : Node V (Fin (m+1)) → Finset (Fin w)),
      Layout c g t w P → g (sites univ) + (w:ℝ)/t ≤ y}

/-- A normalized profile approximated by usable ones of growing width gives its bound. -/
theorem value_ge {k : Table V} (one : k univ = 1) {y : ℝ}
    (dense : ∀ T, k ∈ closure (Usable c y (T+1))) :
    ∃ i, Rate (bits c) (cap c) (top c) (whole (c i) k) ≤ y := by
  let C : ℝ := (program c).core.data.card
  let f : Fin (m+1) → Table V → ℝ := fun i g => g univ + (cap c + (top c + whole (c i) g +
    Rows.plus (branch c i).terms * (1 - g univ))/2^bits c)
  have cont (i) : Continuous (f i) := by
    refine (continuous_apply _).add (continuous_const.add (Continuous.div_const ?_ _))
    exact (continuous_const.add (whole_cont _)).add
      (continuous_const.mul (continuous_const.sub (continuous_apply _)))
  have step (T : ℕ) : ∃ i, f i k ≤ y + C/(T+1:ℕ) := by
    have cl : IsClosed {g : Table V | ∃ i, f i g ≤ y + C/(T+1:ℕ)} := by
      rw [show {g : Table V | ∃ i, f i g ≤ y + C/(T+1:ℕ)} =
        ⋃ i, {g | f i g ≤ y + C/(T+1:ℕ)} by ext; simp]
      exact isClosed_iUnion_of_finite fun i => isClosed_le (cont i) continuous_const
    refine closure_minimal ?_ cl (dense T)
    rintro g ⟨t,h,ht,eq,le,all⟩
    have t0 : (0:ℝ) < t := by exact_mod_cast (Nat.succ_pos T).trans_le ht
    have T0 : (0:ℝ) < (T+1:ℕ) := by exact_mod_cast Nat.succ_pos T
    obtain ⟨w,P,lay,i,hi⟩ := layout (c:=c) le t
    refine ⟨i,?_⟩
    have a := all w P lay
    have b : total c h i ≤ (w:ℝ)/t + C/t := by
      rw [← add_div,le_div_iff₀ t0,mul_comm]
      exact hi
    have d : C/t ≤ C/(T+1:ℕ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) T0 (by exact_mod_cast ht)
    have e : f i g = h (sites univ) + total c h i := by
      simp only [f,total,branch_mark i h h.zero,eq,whole]
    linarith
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset (Fin (m+1))) (fun i => f i k) univ_nonempty
  refine ⟨i,?_⟩
  have e : Rate (bits c) (cap c) (top c) (whole (c i) k) = f i k := by
    simp only [Rate,f,one,sub_self,mul_zero,add_zero]
    ring
  rw [e]
  have lim : Tendsto (fun T : ℕ => y + C/(T+1:ℕ)) atTop (𝓝 y) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
    simpa using this.const_add y
  refine ge_of_tendsto' lim fun T => ?_
  obtain ⟨j,hj⟩ := step T
  exact (hi j (mem_univ j)).trans hj

end Compile
end EntGraph
#print axioms EntGraph.Compile.value_le
#print axioms EntGraph.Compile.value_ge
