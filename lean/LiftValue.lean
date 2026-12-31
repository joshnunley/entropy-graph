import Approx
import ShareCode
import LiftExact

/-! Share replacement for all storage values. Every value grows by the
number of requests minus the number of coordinates. -/
noncomputable section
open Finset Module
namespace EntGraph.Lift
variable {α : Type} [DecidableEq α] {l : Lift α}

omit [DecidableEq α] in
theorem OnGround.old (a : l.OnGround) : EntGraph.Ground l.M l.old := ⟨a.ground⟩

theorem T_sub (a : l.OnGround) (i : α) : l.T i ⊆ l.vertices := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact mem_union_left _ (mem_biUnion.mpr ⟨i,h2 ▸ (a.ground p h1).1,mem_image.mpr ⟨p,hp,rfl⟩⟩)

theorem OnGround.new (a : l.OnGround) : EntGraph.Ground l.vertices l.jobs := by
  constructor
  intro q hq
  rcases mem_union.mp hq with hq | hq
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact ⟨mem_union_right _ hi,T_sub a i⟩
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  exact ⟨T_sub a p.1 (member hp),union_subset ((erase_subset _ _).trans (T_sub a p.1))
    ((a.ground p hp).2.trans subset_union_right)⟩

/-- The common part of the upper bounds. The charge of a coordinate is its bundle slack. -/
theorem upper_bound (a : l.OnGround) {h : Rank α} {r : ℝ}
    (value : h l.M - ∑ j ∈ l.M, slack h l.M (l.T j) ≤ r) :
    h l.vertices ≤ l.old.card - (l.M.card:ℝ) + r := by
  have c : ∑ j ∈ l.M, (((l.T j).card:ℝ)-1) = l.old.card - (l.M.card:ℝ) := by
    rw [sum_sub_distrib,← Nat.cast_sum,count a]
    simp
  rw [← c]
  exact (share_total h l.M l.T).trans (add_le_add le_rfl value)

theorem slack_nn (a : l.OnGround) {h : Rank α} (v : Valid h l.jobs) :
    ∀ i ∈ l.M, 0 ≤ slack h l.M (l.T i) := by
  intro i hi
  obtain ⟨p,e,rfl⟩ := a.demand i hi
  exact (h.cpos _ _).trans (defect a v e)

theorem set_upper (a : l.OnGround) {r : ℝ} (hr : r ∈ setSizes l.vertices l.jobs) :
    r ≤ l.old.card - (l.M.card:ℝ) + setValue l.M l.old := by
  classical
  obtain ⟨t,C,pos,ne,ob,rfl⟩ := hr
  have _ := ne.to_subtype
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  have w : 0 < t * Real.log 2 := mul_pos t0 (Real.log_pos one_lt_two)
  let c : α → C → Bits t := fun v x => read x.1 v
  have small : Fintype.card (Bits t) ≤ 2^t := by simp [Bits]
  have big : Real.log (Fintype.card (Bits t)) ≤ t * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast small)
  let h := codeRank c w big
  have v : Valid h l.jobs := codeRank_valid w big ob
  have size : Real.logb 2 C.card / t ≤ h l.vertices := by
    rw [log_div_log]
    refine div_le_div_of_nonneg_right ?_ w.le
    have sep : ∀ s, (atom c l.vertices s).card ≤ 1 := by
      intro s
      refine card_le_one.mpr fun x hx y hy => ?_
      have := (mem_atom.mp hx).symm.trans (mem_atom.mp hy)
      refine Subtype.ext (funext fun b => ?_)
      have := this b b.2
      simpa only [c,read_mem _ b.2] using this
    have := flat_ge sep
    simpa using this
  refine size.trans (upper_bound a ?_)
  have := approx_set a.old pos small (flat_law (S:=C)) (c:=c) (slack_nn a v) (by
    intro q hq
    have d := defect a v hq
    change ent _ _ _ / _ - ent _ _ _ / _ ≤ _ at d
    rw [← sub_div,div_le_iff₀ w] at d
    linarith)
  exact this

theorem space_upper {F : Type} [Field F] [Fintype F] (a : l.OnGround) {r : ℝ}
    (hr : r ∈ spaceSizes F l.vertices l.jobs) :
    r ≤ l.old.card - (l.M.card:ℝ) + spaceValue F l.M l.old := by
  classical
  obtain ⟨t,C,pos,ob,rfl⟩ := hr
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  let c : α → C →ₗ[F] (Fin t → F) := fun v =>
    if h : v ∈ l.vertices then (LinearMap.proj ⟨v,h⟩).comp C.subtype else 0
  have cr (v : α) (x : C) : c v x = read x.1 v := by
    by_cases h : v ∈ l.vertices <;> simp [c,read,h]
  have small : (finrank F (Fin t → F) : ℝ) ≤ t := by simp
  let h := spaceRank c t0 small
  have ob' : Obeys l.jobs (fun v => (c v : C → Fin t → F)) := by
    intro q hq s x hs
    have := ob q hq s x fun b hb => by
      have := hs b hb
      simpa only [cr] using this
    simpa only [cr] using this
  have v : Valid h l.jobs := spaceRank_valid t0 small ob'
  have size : (finrank F C : ℝ) / t ≤ h l.vertices := by
    refine div_le_div_of_nonneg_right ?_ t0.le
    have : kernel c l.vertices = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      refine Subtype.ext (funext fun b => ?_)
      have := mem_kernel.mp hx b b.2
      rw [cr,read_mem _ b.2] at this
      exact this
    rw [dimOn,this,finrank_bot,Nat.sub_zero]
  refine size.trans (upper_bound a ?_)
  exact approx_space a.old pos (by simp) (c:=c) (slack_nn a v) (by
    intro q hq
    have d := defect a v hq
    change (dimOn _ _ : ℝ) / _ - dimOn _ _ / _ ≤ _ at d
    rw [← sub_div,div_le_iff₀ t0] at d
    linarith)

theorem set_lower (a : l.Clean) {r : ℝ} (hr : r ∈ setSizes l.M l.old) :
    l.old.card - (l.M.card:ℝ) + r ∈ setSizes l.vertices l.jobs := by
  classical
  obtain ⟨t,C,pos,ne,ob,rfl⟩ := hr
  have _ := ne.to_subtype
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  obtain ⟨f,hf⟩ := a.first
  let c : α → C → Bits t := fun v x => read x.1 v
  have sep : ∀ s x, Agree c l.M s x → s = x := by
    intro s x h
    refine Subtype.ext (funext fun b => ?_)
    have := h b b.2
    simpa only [c,read_mem _ b.2] using this
  let Z := l.Free (A:=Bits t) (ZMod 2)
  have _ : Fintype Z := Fintype.ofFinite Z
  have k := setSizes_code (OnGround.new a.toOnGround) (S:=C × Z)
    (shareCode_obeys (F:=ZMod 2) a hf (c:=c) ob) pos (by simp [Bits])
  convert k using 1
  have cnt : (words l.vertices (shareCode (ZMod 2) l f c)).card = C.card * 2^(finrank (ZMod 2) Z) := by
    rw [words_inj fun x y e => shareCode_sep a sep (word_eq.mp e),
      Fintype.card_prod,Fintype.card_coe,Module.card_eq_pow_finrank (K:=ZMod 2) (V:=Z),ZMod.card]
  have dim := free_dim (F:=ZMod 2) (A:=Bits t) a
  simp only [Bits,finrank_fin_fun] at dim
  have dim' : (finrank (ZMod 2) Z : ℝ) + l.M.card * t = l.old.card * t := by exact_mod_cast dim
  have C0 : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr ne
  rw [cnt,Nat.cast_mul,Real.logb_mul C0.ne' (by positivity)]
  push_cast
  rw [Real.logb_pow,Real.logb_self_eq_one one_lt_two,mul_one,add_div,
    show (finrank (ZMod 2) Z : ℝ) = (l.old.card - l.M.card) * t by linarith,
    mul_div_cancel_right₀ _ t0.ne']
  ring

/-- The share code of a linear code is linear. -/
theorem shareCode_linear {F S A : Type} [Field F] [AddCommGroup S] [Module F S] [AddCommGroup A]
    [Module F A] (f : α → α × Finset α) (c : α → S →ₗ[F] A) (v : α) :
    ∃ g : (S × l.Free (A:=A) F) →ₗ[F] A, ⇑g = shareCode F l f (fun a => (c a : S → A)) v := by
  classical
  by_cases h : v ∈ l.M
  · exact ⟨(c v).comp (LinearMap.fst F _ _),by ext x; simp [shareCode,h]⟩
  by_cases e : ∃ p : l.old, l.label p = v
  · refine ⟨(LinearMap.proj (R:=F) (φ:=fun _ : l.old => A) e.choose).comp
      ((Submodule.subtype (l.Free (A:=A) F)).comp (LinearMap.snd F _ _)) +
      if e.choose.1 = f e.choose.1.1 then (c e.choose.1.1).comp (LinearMap.fst F _ _) else 0,?_⟩
    ext x
    simp only [shareCode,h,if_false,dif_pos e,LinearMap.add_apply]
    split <;> simp
  exact ⟨0,by ext x; simp [shareCode,h,e]⟩

theorem space_lower {F : Type} [Field F] [Fintype F] (a : l.Clean) {r : ℝ}
    (hr : r ∈ spaceSizes F l.M l.old) :
    l.old.card - (l.M.card:ℝ) + r ∈ spaceSizes F l.vertices l.jobs := by
  classical
  obtain ⟨t,C,pos,ob,rfl⟩ := hr
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  obtain ⟨f,hf⟩ := a.first
  let c : α → C →ₗ[F] (Fin t → F) := fun v =>
    if h : v ∈ l.M then (LinearMap.proj ⟨v,h⟩).comp C.subtype else 0
  have cr (v : α) (x : C) : c v x = read x.1 v := by
    by_cases h : v ∈ l.M <;> simp [c,read,h]
  have ob' : Obeys l.old (fun v => (c v : C → Fin t → F)) := by
    intro q hq s x hs
    have := ob q hq s x fun b hb => by
      have := hs b hb
      simpa only [cr] using this
    simpa only [cr] using this
  have sep : ∀ s x, Agree (fun v => (c v : C → Fin t → F)) l.M s x → s = x := by
    intro s x h
    refine Subtype.ext (funext fun b => ?_)
    have := h b b.2
    simpa only [cr,read_mem _ b.2] using this
  choose g hg using shareCode_linear (l:=l) f c
  have hg' : (fun v => (g v : (C × l.Free (A:=Fin t → F) F) → Fin t → F)) =
      shareCode F l f (fun a => (c a : C → Fin t → F)) := funext hg
  have k := spaceSizes_code (OnGround.new a.toOnGround) (c:=g)
    (by rw [hg']; exact shareCode_obeys (F:=F) a hf ob') pos (by simp)
  convert k using 1
  have ker : kernel g l.vertices = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    refine shareCode_sep (F:=F) (f:=f) a sep (y:=0) ?_
    rw [← hg']
    exact agree_kernel.mpr (by simpa using hx)
  have dim := free_dim (F:=F) (A:=Fin t → F) a
  simp only [finrank_fin_fun] at dim
  have dim' : (finrank F (l.Free (A:=Fin t → F) F) : ℝ) + l.M.card * t = l.old.card * t := by
    exact_mod_cast dim
  rw [dimOn,ker,finrank_bot,Nat.sub_zero,finrank_prod,Nat.cast_add,add_div,
    show (finrank F (l.Free (A:=Fin t → F) F) : ℝ) = (l.old.card - l.M.card) * t by linarith,
    mul_div_cancel_right₀ _ t0.ne']
  ring

/-- Least upper bounds shift when upper and lower bounds do. -/
theorem shift_sup {X Y : Set ℝ} {s : ℝ} (bX : BddAbove X) (nY : Y.Nonempty)
    (up : ∀ r ∈ X, r ≤ s + sSup Y) (low : ∀ r ∈ Y, s + r ∈ X) : sSup X = s + sSup Y := by
  obtain ⟨y,hy⟩ := nY
  refine le_antisymm (csSup_le ⟨_,low y hy⟩ up) ?_
  rw [← le_sub_iff_add_le']
  exact csSup_le ⟨y,hy⟩ fun r hr => by
    have := le_csSup bX (low r hr)
    linarith

/-- Lemma 3 for unrestricted codes. -/
theorem Clean.setValue (a : l.Clean) : EntGraph.setValue l.vertices l.jobs =
    (l.old.card - (l.M.card:ℝ)) + EntGraph.setValue l.M l.old :=
  shift_sup (setSizes_bdd _ _) ⟨_,setSizes_zero a.toOnGround.old⟩
    (fun _ h => set_upper a.toOnGround h) (fun _ h => set_lower a h)

/-- Lemma 3 for linear codes over a finite field. -/
theorem Clean.spaceValue (F : Type) [Field F] [Fintype F] (a : l.Clean) :
    EntGraph.spaceValue F l.vertices l.jobs =
      (l.old.card - (l.M.card:ℝ)) + EntGraph.spaceValue F l.M l.old :=
  shift_sup (spaceSizes_bdd _ _) ⟨_,spaceSizes_zero _ _⟩
    (fun _ h => space_upper a.toOnGround h) (fun _ h => space_lower a h)

/-- Lemma 3 for polymatroids. -/
theorem Clean.rankValue (a : l.Clean) : EntGraph.rankValue l.vertices l.jobs =
    (l.old.card - (l.M.card:ℝ)) + EntGraph.rankValue l.M l.old := by
  refine shift_sup (rankSizes_bdd _ _) ⟨_,rankSizes_zero _ _⟩ ?_ ?_
  · rintro _ ⟨h,v,rfl⟩
    obtain ⟨g,u,z⟩ := repair a.toOnGround v
    exact z.trans (add_le_add le_rfl (le_csSup (rankSizes_bdd _ _) ⟨g,u,rfl⟩))
  rintro _ ⟨g,u,rfl⟩
  exact ⟨a.rank g,a.forward u,a.total g |>.symm⟩

end EntGraph.Lift
#print axioms EntGraph.Lift.Clean.setValue
#print axioms EntGraph.Lift.Clean.spaceValue
#print axioms EntGraph.Lift.Clean.rankValue
