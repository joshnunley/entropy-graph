import Binning
import Hashing
import Types
import Sizes

/-! Codes that meet the requests up to conditional ranks d j. After repair
by binning or by random linear maps the loss is the sum of the d j. -/
noncomputable section
open Finset Module Filter Topology
namespace EntGraph
variable {α : Type} [DecidableEq α] {M : Finset α} {J : Jobs α}

omit [DecidableEq α] in
theorem logHeight_card {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (p : S → ℝ) (c : α → S → A) (B : Finset α) (n : ℕ) :
    logHeight p c B n = Real.log (Fintype.card (Equiv.Perm (Slots (part p n)))) -
      Real.log (height (part p n) c B) := by
  rw [Fintype.card_perm,slots_card]
  rfl

/-- One table of words, repaired by binning. The scale is n letters of w nats. -/
theorem approx_table (g : Ground M J) {S A : Type} [Fintype S] [Nonempty S] [Fintype A]
    [Nonempty A] {c : α → S → A} {t : ℕ} (pos : 0 < t) (small : Fintype.card A ≤ 2^t)
    {p : S → ℝ} (l : Law p) {n : ℕ} (hn : 0 < n) {e : α → ℝ} (nn : ∀ j ∈ M, 0 ≤ e j)
    (cost : ∀ q ∈ J, logHeight p c ({q.1} ∪ q.2) n - logHeight p c q.2 n ≤ n * e q.1) :
    logHeight p c M n / n ≤ (Real.log 2 + M.card * Real.log (2*M.card*J.card+2)) / n +
      ∑ j ∈ M, e j + t * Real.log 2 * setValue M J := by
  classical
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  let a := part p n
  have even : Even (table a c) (height a c) := fun B σ => table_atom a c B σ
  have hp (B : Finset α) : (0:ℝ) < height a c B := by exact_mod_cast even.pos B
  let q : α → ℕ := fun j => ⌈2*M.card*J.card*Real.exp (n * e j)⌉₊ + 1
  have room : ∀ r ∈ J, 2 * M.card * (J.card * height a c r.2) ≤
      q r.1 * height a c ({r.1} ∪ r.2) := by
    intro r hr
    have h := cost r hr
    rw [logHeight_card,logHeight_card] at h
    have h2 : (height a c r.2 : ℝ) ≤ Real.exp (n * e r.1) * height a c ({r.1} ∪ r.2) := by
      rw [← Real.log_le_log_iff (hp _) (mul_pos (Real.exp_pos _) (hp _)),
        Real.log_mul (Real.exp_pos _).ne' (hp _).ne',Real.log_exp]
      change _ - Real.log (height a c _) - (_ - Real.log (height a c _)) ≤ _ at h
      linarith
    have h3 : 2*M.card*J.card*Real.exp (n * e r.1) ≤ (q r.1 : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      unfold q; push_cast; linarith
    have : (2 * M.card * (J.card * height a c r.2) : ℝ) ≤ q r.1 * height a c ({r.1} ∪ r.2) := by
      calc (2 * M.card * (J.card * height a c r.2) : ℝ)
          ≤ 2 * M.card * (J.card * (Real.exp (n * e r.1) * height a c ({r.1} ∪ r.2))) := by gcongr
        _ = (2*M.card*J.card*Real.exp (n * e r.1)) * height a c ({r.1} ∪ r.2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (hp _).le
    exact_mod_cast this
  obtain ⟨G,hG,ob,sz⟩ := binning even (fun r hr => (g.ground r hr).1) (q:=q)
    (fun _ _ => Nat.succ_pos _) room
  have _ := hG.to_subtype
  have letters : Fintype.card (Slots a → A) ≤ 2^(t*n) := by
    rw [Fintype.card_fun,slots_card,pow_mul]
    exact (Nat.pow_le_pow_left small _).trans
      (Nat.pow_le_pow_right (by positivity) (part_le l n))
  have v := le_csSup (setSizes_bdd M J) (setSizes_code g ob (Nat.mul_pos pos hn) letters)
  let W := (words M (fun x (s : G) => table a c x s)).card
  have W0 : (0:ℝ) < W := by exact_mod_cast words_pos (S:=G) M (fun x (s : G) => table a c x s)
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  have l2 := Real.log_pos one_lt_two
  have v2 : Real.log W ≤ n * (t * Real.log 2 * setValue M J) := by
    rw [log_div_log,div_le_iff₀ (by positivity)] at v
    push_cast at v
    change Real.log W ≤ setValue M J * _ at v
    linarith
  have Q (j : α) : (0:ℝ) < q j := by unfold q; positivity
  have lq : ∀ j ∈ M, Real.log (q j) ≤ Real.log (2*M.card*J.card+2) + n * e j := by
    intro j hj
    have ex : 1 ≤ Real.exp (n * e j) := Real.one_le_exp (mul_nonneg n0.le (nn j hj))
    rw [← Real.log_exp (n * e j),← Real.log_mul (by positivity) (Real.exp_pos _).ne']
    refine Real.log_le_log (Q j) ?_
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2*M.card*J.card*Real.exp (n * e j) by positivity)).le
    unfold q
    push_cast
    nlinarith
  have big : Real.log (Fintype.card (Equiv.Perm (Slots a))) ≤ Real.log 2 +
      ∑ j ∈ M, Real.log (q j) + Real.log (height a c M) + Real.log W := by
    have P : (0:ℝ) < ∏ j ∈ M, (q j : ℝ) := prod_pos fun j _ => Q j
    rw [← Real.log_prod (fun j _ => (Q j).ne'),← Real.log_mul two_ne_zero P.ne',
      ← Real.log_mul (by positivity) (hp M).ne',← Real.log_mul (mul_pos (by positivity) (hp M)).ne' W0.ne']
    refine Real.log_le_log (by exact_mod_cast Fintype.card_pos) ?_
    exact_mod_cast sz
  have s := sum_le_sum lq
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at s
  have h := logHeight_card p c M n
  change _ = _ - Real.log (height a c M) at h
  have fin : logHeight p c M n ≤ Real.log 2 + M.card * Real.log (2*M.card*J.card+2) +
      n * (∑ j ∈ M, e j + t * Real.log 2 * setValue M J) := by linarith
  calc _ ≤ (Real.log 2 + M.card * Real.log (2*M.card*J.card+2) +
      n * (∑ j ∈ M, e j + t * Real.log 2 * setValue M J)) / n :=
        div_le_div_of_nonneg_right fin n0.le
    _ = _ := by rw [add_div,mul_div_cancel_left₀ _ n0.ne']; ring

/-- A storage code with conditional ranks at most d j given the known coordinates. -/
theorem approx_set (g : Ground M J) {S A : Type} [Fintype S] [Nonempty S] [Fintype A]
    [Nonempty A] {c : α → S → A} {t : ℕ} (pos : 0 < t) (small : Fintype.card A ≤ 2^t)
    {p : S → ℝ} (l : Law p) {d : α → ℝ} (nn : ∀ j ∈ M, 0 ≤ d j)
    (cost : ∀ q ∈ J, ent p c ({q.1} ∪ q.2) - ent p c q.2 ≤ t * Real.log 2 * d q.1) :
    ent p c M / (t * Real.log 2) - ∑ j ∈ M, d j ≤ setValue M J := by
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  have w : 0 < t * Real.log 2 := mul_pos t0 (Real.log_pos one_lt_two)
  suffices h : ent p c M ≤ t * Real.log 2 * ∑ j ∈ M, d j + t * Real.log 2 * setValue M J by
    rw [sub_le_iff_le_add,div_le_iff₀ w]
    linarith
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  let δ := ε / (2*M.card+1)
  have δ0 : 0 < δ := by unfold δ; positivity
  let e : α → ℝ := fun j => t * Real.log 2 * d j + 2*δ
  have total : ∑ j ∈ M, e j ≤ t * Real.log 2 * ∑ j ∈ M, d j + ε := by
    unfold e
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    have : (M.card:ℝ) * (2*δ) ≤ ε := by
      unfold δ
      rw [show (M.card:ℝ) * (2*(ε / (2*M.card+1))) = ε * ((2*M.card)/(2*M.card+1)) by ring]
      refine mul_le_of_le_one_right ε0.le ((div_le_one (by positivity)).mpr (by linarith))
    linarith
  have close (B : Finset α) : ∀ᶠ n : ℕ in atTop, |logHeight p c B n / n - ent p c B| < δ := by
    have := Metric.tendsto_nhds.mp (height_limit l c B) δ δ0
    simpa only [Real.dist_eq] using this
  have ev : ∀ᶠ n : ℕ in atTop, logHeight p c M n / n ≤
      (Real.log 2 + M.card * Real.log (2*M.card*J.card+2)) / n +
      ∑ j ∈ M, e j + t * Real.log 2 * setValue M J := by
    have a1 : ∀ᶠ n : ℕ in atTop, ∀ q ∈ J, |logHeight p c ({q.1} ∪ q.2) n / n -
        ent p c ({q.1} ∪ q.2)| < δ := (eventually_all_finset J).mpr fun q _ => close _
    have a2 : ∀ᶠ n : ℕ in atTop, ∀ q ∈ J, |logHeight p c q.2 n / n - ent p c q.2| < δ :=
      (eventually_all_finset J).mpr fun q _ => close _
    filter_upwards [a1,a2,eventually_gt_atTop 0] with n h1 h2 hn
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    refine approx_table g pos small l hn (fun j hj => ?_) fun q hq => ?_
    · have := mul_nonneg w.le (nn j hj)
      unfold e; linarith
    have b1 := (abs_lt.mp (h1 q hq)).2
    have b2 := (abs_lt.mp (h2 q hq)).1
    have b3 := cost q hq
    have : (logHeight p c ({q.1} ∪ q.2) n - logHeight p c q.2 n) / n ≤ e q.1 := by
      rw [sub_div]; unfold e; linarith
    rw [div_le_iff₀ n0] at this
    linarith
  have lim : Tendsto (fun n : ℕ => (Real.log 2 + M.card * Real.log (2*M.card*J.card+2)) / (n:ℝ) +
      ∑ j ∈ M, e j + t * Real.log 2 * setValue M J) atTop
      (𝓝 (0 + ∑ j ∈ M, e j + t * Real.log 2 * setValue M J)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat _).add_const _).add_const _
  have := le_of_tendsto_of_tendsto (height_limit l c M) lim ev
  linarith

/-- The same for a linear code. -/
theorem approx_space {F : Type} [Field F] [Fintype F] (g : Ground M J) {S A : Type}
    [AddCommGroup S] [Module F S] [FiniteDimensional F S] [AddCommGroup A] [Module F A]
    [FiniteDimensional F A] {c : α → S →ₗ[F] A} {t : ℕ} (pos : 0 < t) (small : finrank F A ≤ t)
    {d : α → ℝ} (nn : ∀ j ∈ M, 0 ≤ d j)
    (cost : ∀ q ∈ J, (dimOn c ({q.1} ∪ q.2) : ℝ) - dimOn c q.2 ≤ t * d q.1) :
    (dimOn c M : ℝ) / t - ∑ j ∈ M, d j ≤ spaceValue F M J := by
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  have each (l : ℕ) (hl : 0 < l) : (dimOn c M : ℝ) / t ≤
      (M.card * J.card / t) / l + ∑ j ∈ M, d j + spaceValue F M J := by
    have l0 : (0:ℝ) < l := by exact_mod_cast hl
    let r : α → ℕ := fun j => ⌊l * (t * d j)⌋₊ + J.card
    obtain ⟨U,ob,hU⟩ := hashing (power l c) (fun q hq => (g.ground q hq).1) (r:=r) (by
      intro q hq
      have two : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have e : dimOn (power l c) ({q.1} ∪ q.2) - dimOn (power l c) q.2 ≤ ⌊l * (t * d q.1)⌋₊ := by
        refine Nat.le_floor ?_
        rw [power_dim,power_dim,← Nat.mul_sub,Nat.cast_mul,
          Nat.cast_sub (dimOn_mono subset_union_right)]
        exact mul_le_mul_of_nonneg_left (cost q hq) l0.le
      unfold r
      rw [pow_add,mul_comm]
      refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) e) ?_
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left two _))
    let u : α → U →ₗ[F] (Fin l → A) := fun a => (power l c a).domRestrict U
    have small' : finrank F (Fin l → A) ≤ t * l := by
      rw [finrank_pi_fintype]
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ small
    have v := le_csSup (spaceSizes_bdd M J) (spaceSizes_code g (c:=u) ob (Nat.mul_pos pos hl) small')
    have ker : finrank F (kernel u M) ≤ finrank F (kernel (power l c) M) := by
      have : (kernel u M).map U.subtype ≤ kernel (power l c) M := by
        rintro _ ⟨x,hx,rfl⟩
        exact mem_kernel.mpr fun b hb => mem_kernel.mp hx b hb
      rw [← Submodule.finrank_map_subtype_eq U (kernel u M)]
      exact Submodule.finrank_mono this
    have dim : dimOn (power l c) M ≤ dimOn u M + ∑ j ∈ M, r j := by
      have := Submodule.finrank_le (kernel u M)
      unfold dimOn
      omega
    rw [power_dim] at dim
    have sumr : ((∑ j ∈ M, r j : ℕ):ℝ) ≤ l * t * ∑ j ∈ M, d j + M.card * J.card := by
      push_cast
      have : ∀ j ∈ M, (r j : ℝ) ≤ l * t * d j + J.card := by
        intro j hj
        have := Nat.floor_le (mul_nonneg l0.le (mul_nonneg t0.le (nn j hj)))
        unfold r; push_cast; linarith
      refine (sum_le_sum this).trans (le_of_eq ?_)
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    have dim' : (l * dimOn c M : ℝ) ≤ dimOn u M + ((∑ j ∈ M, r j : ℕ):ℝ) := by exact_mod_cast dim
    rw [div_le_iff₀ (by positivity)] at v
    push_cast at v
    change (dimOn u M : ℝ) ≤ spaceValue F M J * _ at v
    rw [div_le_iff₀ t0]
    have key : (l:ℝ) * dimOn c M ≤ l * ((M.card * J.card / t / l + ∑ j ∈ M, d j +
        spaceValue F M J) * t) := by
      have : (l:ℝ) * ((M.card * J.card / t / l + ∑ j ∈ M, d j + spaceValue F M J) * t) =
          M.card * J.card + l * t * ∑ j ∈ M, d j + spaceValue F M J * (t * l) := by
        field_simp
      rw [this]
      linarith
    exact le_of_mul_le_mul_left key l0
  have lim : Tendsto (fun l : ℕ => ((M.card * J.card / t : ℝ)) / (l:ℝ) + ∑ j ∈ M, d j +
      spaceValue F M J) atTop (𝓝 (0 + ∑ j ∈ M, d j + spaceValue F M J)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat _).add_const _).add_const _
  have := ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun l hl => each l hl)
  linarith

end EntGraph
#print axioms EntGraph.approx_table
#print axioms EntGraph.approx_set
#print axioms EntGraph.approx_space
