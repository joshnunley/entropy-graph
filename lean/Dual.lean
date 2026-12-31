import Index
import Cover
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Equation (7): on a graph with v vertices the index coding rate is v minus
the storage value, for unrestricted codes, linear codes and polymatroids. -/
noncomputable section
open Finset Module Filter Topology
namespace EntGraph

/-- An infimum and a supremum that determine each other. -/
theorem dual_values {X Y : Set ℝ} {v : ℝ} (bdd : BddAbove X) (ne : X.Nonempty)
    (low : ∀ y ∈ Y, ∃ x ∈ X, v - x ≤ y) (up : ∀ x ∈ X, ∀ e > 0, ∃ y ∈ Y, y ≤ v - x + e) :
    sInf Y = v - sSup X := by
  have lb : ∀ y ∈ Y, v - sSup X ≤ y := fun y hy => by
    obtain ⟨x,hx,h⟩ := low y hy
    linarith [le_csSup bdd hx]
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,_⟩ := up x hx 1 one_pos
  refine le_antisymm ?_ (le_csInf ⟨y,hy⟩ lb)
  rw [le_sub_comm]
  refine csSup_le ⟨x,hx⟩ fun z hz => ?_
  rw [le_sub_comm]
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨w,hw,h⟩ := up z hz e he
  exact (csInf_le ⟨_,lb⟩ hw).trans h

variable {W : Type} [Fintype W] [DecidableEq W] {G : W → Finset W}

/-- A largest set of messages with one broadcast is a storage set. -/
theorem code_low {r : ℝ} (h : r ∈ codeRates G) :
    ∃ x ∈ setSizes univ (arcs G), Fintype.card W - x ≤ r := by
  classical
  obtain ⟨t,M,enc,pos,d,rfl⟩ := h
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  have M0 : 0 < M := (enc 0).pos
  have _ : Nonempty (Fin M) := ⟨enc 0⟩
  obtain ⟨q,_,hq⟩ := exists_le_of_sum_le (s:=(univ : Finset (Fin M))) univ_nonempty
    (f:=fun _ => Fintype.card (W → Bits t))
    (g:=fun q => M * (univ.filter fun x => enc x = q).card) (by
      rw [sum_const,← mul_sum,card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_left _ (card_eq_sum_card_fiberwise (f:=enc) (t:=univ)
        (fun _ _ => mem_univ _)).le)
  have total : Fintype.card (W → Bits t) = 2^(t*Fintype.card W) := by simp [Bits,pow_mul]
  rw [total] at hq
  have ne : (univ.filter fun x => enc x = q).Nonempty := by
    refine card_pos.mp (Nat.pos_of_ne_zero fun z => ?_)
    rw [z,mul_zero] at hq
    exact absurd hq (not_le.mpr (by positivity))
  refine ⟨_,arcs_set pos ne fun v x hx y hy a => decodes_iff.mp d v x y
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) a,?_⟩
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ t0]
  have C0 : (0:ℝ) < (univ.filter fun x => enc x = q).card := by exact_mod_cast card_pos.mpr ne
  rw [← Real.logb_mul (by exact_mod_cast M0.ne') C0.ne']
  have k : ((2:ℝ)^(t*Fintype.card W)) ≤ M * (univ.filter fun x => enc x = q).card := by
    exact_mod_cast hq
  have := Real.logb_le_logb_of_le one_lt_two (by positivity) k
  rw [Real.logb_pow,Real.logb_self_eq_one one_lt_two,mul_one,Nat.cast_mul] at this
  linarith

/-- Translates of a power of a storage set give a code. -/
theorem code_power {t m N : ℕ} {C : Finset (W → Bits t)} (pos : 0 < t) (hm : 0 < m)
    (ne : C.Nonempty) (o : ∀ v, ∀ x ∈ C, ∀ y ∈ C, (∀ u ∈ G v, x u = y u) → x v = y v)
    (big : Real.log ((2:ℝ)^(t*Fintype.card W*m)) *
      ((2:ℝ)^(t*Fintype.card W) / C.card)^m < N) :
    Real.logb 2 N / (t*m : ℕ) ∈ codeRates G := by
  classical
  let D : Finset (Fin m → W → Bits t) := Fintype.piFinset fun _ => C
  have cD : D.card = C.card^m := by simp [D]
  have cG : Fintype.card (Fin m → W → Bits t) = 2^(t*Fintype.card W*m) := by simp [Bits,pow_mul]
  obtain ⟨z,hz⟩ := cover (C:=D) (N:=N) (by
    rw [cD,cG]
    push_cast
    rw [pow_mul _ _ m,← div_pow,← pow_mul]
    exact big) (Fintype.piFinset_nonempty.mpr fun _ => ne)
  choose f hf using hz
  let enc : (W → Fin m → Bits t) → Fin N := fun x => f fun i v => x v i
  have d : Decodes G enc := by
    refine decodes_iff.mpr fun v x y e a => funext fun i => ?_
    have hx := Fintype.mem_piFinset.mp (hf fun i v => x v i) i
    have hy := Fintype.mem_piFinset.mp (hf fun i v => y v i) i
    change f (fun i v => x v i) = f fun i v => y v i at e
    rw [← e] at hy
    have := o v _ hx _ hy fun u hu => by
      simp only [Pi.sub_apply]
      rw [a u hu]
    simpa using this
  have := codeRates_of (t:=t*m) (Nat.mul_pos pos hm) (by simp [Bits,pow_mul]) d
  rwa [Fintype.card_fin] at this

theorem code_up {x : ℝ} (h : x ∈ setSizes univ (arcs G)) {e : ℝ} (he : 0 < e) :
    ∃ r ∈ codeRates G, r ≤ Fintype.card W - x + e := by
  obtain ⟨t,C,pos,ne,o,rfl⟩ := set_arcs h
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  have C0 : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr ne
  let v := Fintype.card W
  let L := Real.log 2 * (t*v)
  have L0 : 0 ≤ L := by positivity
  let q := (2:ℝ)^(t*v) / C.card
  have q1 : 1 ≤ q := by
    rw [one_le_div C0]
    have : C.card ≤ 2^(t*v) := (card_le_univ C).trans (by simp [Bits,pow_mul,v])
    exact_mod_cast this
  -- the overhead per symbol tends to zero
  have lim : Tendsto (fun m : ℕ => Real.log (L*m+2) / (Real.log 2 * t) / m) atTop (𝓝 0) := by
    have a : Tendsto (fun m : ℕ => ((L+2)*m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have b := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp a
    have c := b.const_mul ((L+2)/(Real.log 2 * t))
    rw [mul_zero] at c
    refine squeeze_zero' ?_ ?_ c
    · filter_upwards with m
      have : 0 ≤ Real.log (L*m+2) := Real.log_nonneg (by nlinarith [mul_nonneg L0 (Nat.cast_nonneg (α:=ℝ) m)])
      positivity
    filter_upwards [eventually_gt_atTop 0] with m hm
    have m0 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have l2 := Real.log_pos one_lt_two
    have le : Real.log (L*m+2) ≤ Real.log ((L+2)*m) := by
      refine Real.log_le_log (by positivity) ?_
      nlinarith
    simp only [Function.comp,id]
    calc Real.log (L*m+2) / (Real.log 2 * t) / m ≤ Real.log ((L+2)*m) / (Real.log 2 * t) / m := by
          gcongr
      _ = (L+2)/(Real.log 2 * t) * (Real.log ((L+2)*m) / ((L+2)*m)) := by field_simp
  obtain ⟨m,hm,small⟩ := ((eventually_gt_atTop 0).and (lim.eventually (gt_mem_nhds he))).exists
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  let N := ⌊L*m*q^m⌋₊ + 1
  have big : Real.log ((2:ℝ)^(t*v*m)) * q^m < N := by
    rw [Real.log_pow]
    push_cast [N]
    have := Nat.lt_floor_add_one (L*m*q^m)
    simp only [L] at this ⊢
    calc _ = Real.log 2 * (t*v) * m * q^m := by ring
      _ < _ := this
  refine ⟨_,code_power pos hm ne o big,?_⟩
  have N0 : (0:ℝ) < N := by exact_mod_cast Nat.succ_pos _
  have qm : 1 ≤ q^m := one_le_pow₀ q1
  have upN : (N:ℝ) ≤ (L*m+2) * q^m := by
    push_cast [N]
    have := Nat.floor_le (a:=L*m*q^m) (by positivity)
    nlinarith
  have lg : Real.logb 2 N ≤ Real.logb 2 (L*m+2) + m * (t*v - Real.logb 2 C.card) := by
    refine (Real.logb_le_logb_of_le one_lt_two N0 upN).trans (le_of_eq ?_)
    have two : (2:ℝ)^(t*v) ≠ 0 := by positivity
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_div two C0.ne',
      Real.logb_pow,Real.logb_self_eq_one one_lt_two]
    push_cast; ring
  have s : Real.logb 2 (L*m+2) / t / m < e := by
    refine lt_of_eq_of_lt ?_ small
    rw [Real.logb]; field_simp
  calc Real.logb 2 N / (t*m : ℕ) ≤
      (Real.logb 2 (L*m+2) + m * (t*v - Real.logb 2 C.card)) / (t*m : ℕ) := by gcongr
    _ = v - Real.logb 2 C.card / t + Real.logb 2 (L*m+2) / t / m := by
      push_cast; field_simp; ring
    _ ≤ _ := by linarith

/-- Equation (7) for unrestricted codes. -/
theorem code_dual : codeRate G = Fintype.card W - setValue univ (arcs G) :=
  dual_values (setSizes_bdd _ _) ⟨_,setSizes_zero arcs_ground⟩ (fun _ h => code_low h)
    fun _ h _ he => code_up h he

/-- Equation (7) for polymatroids. -/
theorem rank_dual : shannonRate G = Fintype.card W - rankValue univ (arcs G) := by
  rw [shannonRate,graphRanks_eq,rankValue]

end EntGraph
#print axioms EntGraph.code_dual
#print axioms EntGraph.rank_dual
