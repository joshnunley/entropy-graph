import Optimum
import RealCode
import Relabel

/-! Unrestricted codes reach the bound of the almost-entropic cone, and no more. -/
noncomputable section
open Finset Filter Topology
namespace EntGraph
open Node

theorem ent_congr {α β S A B : Type} [Fintype S] (p : S → ℝ) {c : α → S → A} {d : β → S → B}
    {C : Finset α} {D : Finset β} (h : ∀ s x, Agree c C s x ↔ Agree d D s x) :
    ent p c C = ent p d D := by
  have a (s) : atom c C s = atom d D s := by
    ext x
    rw [mem_atom,mem_atom,h]
  simp only [ent,mass,a]

theorem agree_sites {V I S A : Type} {c : Node V I → S → A} {B : Finset V} {s x : S} :
    Agree c (sites B) s x ↔ Agree (fun v => c (.site v)) B s x := by
  constructor
  · exact fun h v hv => h _ (mem_sites.mpr ⟨v,hv,rfl⟩)
  intro h a ha
  obtain ⟨v,hv,rfl⟩ := mem_sites.mp ha
  exact h v hv

theorem Even.count {α S A : Type} [Fintype S] {c : α → S → A} {n : Finset α → ℕ} (e : Even c n)
    (M : Finset α) : (words M c).card * n M = Fintype.card S := by
  classical
  have key : ∀ w ∈ univ.image (word M c), (univ.filter fun s => word M c s = w).card = n M := by
    intro w hw
    obtain ⟨y,_,rfl⟩ := mem_image.mp hw
    rw [← e M y]
    congr 1
    ext x
    rw [mem_filter,mem_atom,word_eq]
    exact ⟨fun h => h.2.symm,fun h => ⟨mem_univ _,h.symm⟩⟩
  have h := card_eq_sum_card_image (word M c) (univ : Finset S)
  rw [sum_const_nat key,card_univ] at h
  rw [h]
  unfold words
  congr!

/-- Letters can be renamed by t bits when there are at most 2^t words. -/
theorem recode {V S A : Type} [Fintype V] [Fintype S] {c : V → S → A} {t : ℕ}
    (h : (words univ c).card ≤ 2^t) :
    ∃ b : V → S → Bits t, ∀ v s x, b v s = b v x ↔ c v s = c v x := by
  classical
  have ex (v : V) : ∃ f : S → Bits t, ∀ s x, f s = f x ↔ c v s = c v x := by
    let W := univ.image (c v)
    have le : W.card ≤ (words univ c).card := by
      refine card_le_card_of_surjOn (fun w : ↥(univ : Finset V) → A => w ⟨v,mem_univ v⟩) ?_
      intro y hy
      obtain ⟨s,_,rfl⟩ := mem_image.mp hy
      exact ⟨word univ c s,mem_image_of_mem _ (mem_univ s),rfl⟩
    have ne : Nonempty (W ↪ Bits t) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_coe,card_bits]
      exact le.trans h
    obtain ⟨j⟩ := ne
    refine ⟨fun s => j ⟨c v s,mem_image_of_mem _ (mem_univ s)⟩,fun s x => ?_⟩
    rw [j.injective.eq_iff,Subtype.mk.injEq]
  choose b hb using ex
  exact ⟨b,hb⟩

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} {c : Fin (m+1) → Finset V →₀ ℤ}

/-- A code with uniform classes on the sites is usable at every width that holds its words. -/
theorem code_usable {S A : Type} [Fintype S] [Nonempty S] {x : V → S → A} {n : Finset V → ℕ}
    (e : Even x n) {T t : ℕ} (ht : T + 1 ≤ t) (room : (words univ x).card ≤ 2^t) {y : ℝ}
    (hy : ∀ r ∈ setSizes (program c).nodes (program c).jobs, r ≤ y) :
    (fun B => (Real.log (Fintype.card S) - Real.log (n B)) / (t * Real.log 2)) ∈
      Usable c y (T+1) := by
  have pos : 0 < t := (Nat.succ_pos T).trans_le ht
  obtain ⟨b,hb⟩ := recode room
  let d : Node V (Fin (m+1)) → S → Bits t := spread Node.site (fun _ => 0) b
  have inj : Function.Injective (Node.site : V → Node V (Fin (m+1))) := fun _ _ h => Node.site.inj h
  have dv (v : V) : d (.site v) = b v := spread_val inj _ _ v
  have ag (C : Finset (Node V (Fin (m+1)))) (s z : S) :
      Agree d C s z ↔ Agree x (univ.filter fun v => .site v ∈ C) s z := by
    constructor
    · intro h v hv
      have := h _ (mem_filter.mp hv).2
      rwa [dv,hb] at this
    intro h a ha
    by_cases k : ∃ v, Node.site v = a
    · obtain ⟨v,rfl⟩ := k
      rw [dv,hb]
      exact h v (mem_filter.mpr ⟨mem_univ v,ha⟩)
    simp only [d,spread,dif_neg k]
  have ev : Even d fun C => n (univ.filter fun v => .site v ∈ C) := by
    intro C s
    refine Eq.trans ?_ (e _ s)
    congr 1
    ext z
    rw [mem_atom,mem_atom,ag]
  have val (B : Finset V) : codeRank d (two_log pos) (bits_log t) (sites B) =
      (Real.log (Fintype.card S) - Real.log (n B)) / (t * Real.log 2) := by
    have hs : (univ.filter fun v => (.site v : Node V (Fin (m+1))) ∈ sites B) = B := by
      ext v
      simp [mem_sites]
    rw [codeRank_val,flat_ent (ev _)]
    beta_reduce
    rw [hs]
  refine ⟨t,codeRank d (two_log pos) (bits_log t),ht,val,?_,?_⟩
  · rw [val,div_le_one (two_log pos)]
    have n0 : (0:ℝ) < n univ := by exact_mod_cast e.pos _
    have w0 : (0:ℝ) < (words univ x).card := by exact_mod_cast words_pos _ _
    have k : ((words univ x).card : ℝ) * n univ = Fintype.card S := by exact_mod_cast e.count univ
    rw [← k,Real.log_mul w0.ne' n0.ne',add_sub_cancel_right,← Real.log_pow]
    exact Real.log_le_log w0 (by exact_mod_cast room)
  intro w P lay
  obtain ⟨r,hr,h⟩ := code_real ev pos lay
  exact h.trans (hy r hr)

/-- Type classes of growing length approximate every normalized almost-entropic profile. -/
theorem code_dense {k : Table V} (hk : k ∈ unit (entropic V)) {y : ℝ}
    (hy : ∀ r ∈ setSizes (program c).nodes (program c).jobs, r ≤ y) (T : ℕ) :
    k ∈ closure (Usable c y (T+1)) := by
  classical
  obtain ⟨hk,one⟩ := hk
  refine closure_minimal ?_ isClosed_closure (dense_section univ (fun f hf pos => ?_) hk one)
  swap
  · rw [norm_smul]
    exact cone_scale hf (inv_nonneg.mpr pos.le)
  rintro _ ⟨⟨r,_,_,⟨S,A,_,_,p,x,l,rfl⟩,rfl⟩,one⟩
  have l2 := Real.log_pos one_lt_two
  have hE : ent p x univ ≠ 0 := by
    intro h
    simp [h] at one
  have E0 : 0 < ent p x univ := lt_of_le_of_ne (by
    have := l.ent_mono (c:=x) (empty_subset (univ : Finset V))
    rwa [l.ent_zero] at this) hE.symm
  have rE : r = Real.log 2 / ent p x univ := by
    rw [eq_div_iff hE]
    have : r * (ent p x univ / Real.log 2) = 1 := one
    field_simp at this
    exact this
  let H := logHeight p x
  let t : ℕ → ℕ := fun n => ⌈H univ n / Real.log 2⌉₊
  have hlim (B) : Tendsto (fun n : ℕ => H B n / n) atTop (𝓝 (ent p x B)) := height_limit l x B
  have grow : Tendsto (fun n : ℕ => H univ n / Real.log 2) atTop atTop := by
    have := ((hlim univ).pos_mul_atTop E0 tendsto_natCast_atTop_atTop).atTop_div_const l2
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have tlim : Tendsto (fun n : ℕ => (t n:ℝ) * Real.log 2 / n) atTop (𝓝 (ent p x univ)) := by
    have up : Tendsto (fun n : ℕ => H univ n / n + Real.log 2 / n) atTop (𝓝 (ent p x univ)) := by
      simpa using (hlim univ).add (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim univ) up ?_ ?_
    · filter_upwards with n
      refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
      rw [← div_le_iff₀ l2]
      exact Nat.le_ceil _
    filter_upwards [grow.eventually (eventually_ge_atTop 0)] with n hn
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
    have := (Nat.ceil_lt_add_one hn).le
    calc (t n:ℝ) * Real.log 2 ≤ (H univ n / Real.log 2 + 1) * Real.log 2 :=
          mul_le_mul_of_nonneg_right this l2.le
      _ = _ := by field_simp
  have lim : Tendsto (fun n : ℕ => (fun B => H B n / (t n * Real.log 2) : Table V)) atTop
      (𝓝 (r • fun B => ent p x B / Real.log 2)) := by
    refine tendsto_pi_nhds.mpr fun B => ?_
    have e : (r • fun B => ent p x B / Real.log 2) B = ent p x B / ent p x univ := by
      simp only [Pi.smul_apply,smul_eq_mul,rE]
      field_simp
    rw [e]
    refine ((hlim B).div tlim hE).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ this]
  refine mem_closure_of_tendsto lim ?_
  filter_upwards [grow.eventually (eventually_ge_atTop ((T+1:ℕ):ℝ))] with n hn
  have ht : T + 1 ≤ t n := by exact_mod_cast hn.trans (Nat.le_ceil _)
  have ev : Even (table (part p n) x) (height (part p n) x) := table_atom _ _
  have cS : Fintype.card (Equiv.Perm (Slots (part p n))) = (∑ s, part p n s).factorial := by
    rw [Fintype.card_perm,slots_card]
  have room : (words univ (table (part p n) x)).card ≤ 2^(t n) := by
    have n0 : (0:ℝ) < height (part p n) x univ := by exact_mod_cast ev.pos _
    have w0 : (0:ℝ) < (words univ (table (part p n) x)).card := by exact_mod_cast words_pos _ _
    have k : ((words univ (table (part p n) x)).card : ℝ) * height (part p n) x univ =
        (∑ s, part p n s).factorial := by exact_mod_cast (ev.count univ).trans cS
    have eq : Real.log (words univ (table (part p n) x)).card = H univ n := by
      simp only [H,logHeight]
      rw [← k,Real.log_mul w0.ne' n0.ne',add_sub_cancel_right]
    have le : Real.log (words univ (table (part p n) x)).card ≤ Real.log ((2:ℝ)^(t n)) := by
      rw [eq,Real.log_pow,← div_le_iff₀ l2]
      exact Nat.le_ceil _
    exact_mod_cast (Real.log_le_log_iff w0 (by positivity)).mp le
  have := code_usable (c:=c) ev ht room hy
  rw [cS] at this
  exact this

/-- Storage sets obey the bound of the almost-entropic cone. -/
theorem code_bound {R : ℝ} (hR : ∀ k ∈ unit (entropic V), ∃ i, whole (c i) k ≤ R)
    (ne : (unit (entropic V)).Nonempty) {r : ℝ}
    (hr : r ∈ setSizes (program c).nodes (program c).jobs) :
    r ≤ Rate (bits c) (cap c) (top c) R := by
  obtain ⟨t,C,pos,nC,o,rfl⟩ := hr
  have _ := nC.to_subtype
  let d : Node V (Fin (m+1)) → C → Bits t := fun a x => read x.1 a
  let h := codeRank d (two_log pos) (bits_log t)
  have l2 := Real.log_pos one_lt_two
  have low : Real.logb 2 C.card / t ≤ h (program c).nodes := by
    rw [log_div_log,codeRank_val]
    refine div_le_div_of_nonneg_right ?_ (two_log pos).le
    have := flat_ge (c:=d) (B:=(program c).nodes) (n:=1) (fun s => by
      refine card_le_one.mpr fun x hx y hy => ?_
      have k := (mem_atom.mp hx).symm.trans (mem_atom.mp hy)
      refine Subtype.ext (funext fun a => ?_)
      have := k a a.2
      simpa only [d,read_mem _ a.2] using this)
    simpa using this
  refine low.trans (value_le entropic_poly ne hR (codeRank_valid _ _ o) fun p => ?_)
  refine subset_closure ⟨(ent (flat C) (fun v => d (.site v)) univ / Real.log 2)⁻¹,?_,_,
    ⟨C,Bits t,inferInstance,inferInstance,flat C,fun v => d (.site v),flat_law,rfl⟩,?_⟩
  · refine inv_nonneg.mpr (div_nonneg ?_ l2.le)
    have := flat_law.ent_mono (c:=fun v => d (.site v)) (empty_subset (univ : Finset V))
    rwa [flat_law.ent_zero] at this
  funext A
  have e (B : Finset V) : h (sites B) = ent (flat C) (fun v => d (.site v)) B / (t * Real.log 2) := by
    rw [codeRank_val]
    congr 1
    exact ent_congr _ fun s x => agree_sites
  rw [e] at p
  have p' : ent (flat C) (fun v => d (.site v)) univ ≠ 0 := by
    intro z
    rw [z,zero_div] at p
    exact lt_irrefl _ p
  have t0 : (t:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [e,e]
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp

end Compile
end EntGraph
#print axioms EntGraph.Compile.code_dense
#print axioms EntGraph.Compile.code_bound
