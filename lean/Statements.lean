import InputSize

/-! The numbered results in the terms of the paper. Theorem 1 is `theorem_one`
in InputSize. This file has Lemma 3 for the four quantities, and the
remark on positive optima after Theorem 1. -/
noncomputable section
open Finset
namespace EntGraph

/-- Lemma 3. Coordinates M with s requests, at least one for each coordinate, become a
loopless graph on |M| + s vertices. In all four cases the number of vertices minus the rate
of the graph is s - |M| plus the storage value of the old problem. -/
theorem share_replacement {α : Type} [DecidableEq α] [Infinite α] {M : Finset α} {old : Jobs α}
    (inside : ∀ p ∈ old, p.1 ∈ M ∧ p.2 ⊆ M) (demand : ∀ i ∈ M, ∃ p ∈ old, p.1 = i) :
    ∃ (n : ℕ) (G : Fin n → Finset (Fin n)), n = M.card + old.card ∧ (∀ v, v ∉ G v) ∧
      n - codeRate G = old.card - (M.card:ℝ) + setValue M old ∧
      (∀ (F : Type) [Field F] [Finite F],
        n - linearRate F G = old.card - (M.card:ℝ) + spaceValue F M old) ∧
      n - fieldRate G = old.card - (M.card:ℝ) + fieldValue M old ∧
      n - shannonRate G = old.card - (M.card:ℝ) + rankValue M old := by
  obtain ⟨T,far,size⟩ := Infinite.exists_superset_card_eq M (M.card + old.card)
    (Nat.le_add_right _ _)
  have room : (T \ M).card = old.card := by
    rw [card_sdiff_of_subset far,size,Nat.add_sub_cancel_left]
  let e : old ≃ ↥(T \ M) := Fintype.equivOfCardEq (by simp [room])
  let label : α × Finset α → α := fun p => if h : p ∈ old then (e ⟨p,h⟩).1 else p.1
  have lab (p) (h : p ∈ old) : label p = (e ⟨p,h⟩).1 := dif_pos h
  let l : Lift α := ⟨M,old,label⟩
  have cl : l.Clean := by
    refine ⟨⟨inside,demand,?_⟩,?_⟩
    · intro p hp q hq h
      change label p = label q at h
      rw [lab p hp,lab q hq] at h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
    refine disjoint_left.mpr fun a ha hM => ?_
    obtain ⟨i,_,ha⟩ := mem_biUnion.mp ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    have hp : p ∈ old := (mem_filter.mp hp).1
    change label p ∈ M at hM
    rw [lab p hp] at hM
    exact (mem_sdiff.mp (e ⟨p,hp⟩).2).2 hM
  obtain ⟨f,G,nm,loop⟩ := cl.names
  refine ⟨_,G,cl.size,loop,?_,?_,?_,?_⟩
  · rw [code_dual,setValue,nm.setSizes,Fintype.card_fin,sub_sub_cancel]
    exact cl.setValue
  · intro F _ _
    have _ := Fintype.ofFinite F
    rw [linear_dual,spaceValue,nm.spaceSizes,Fintype.card_fin,sub_sub_cancel]
    exact cl.spaceValue F
  · rw [field_dual,fieldValue,nm.fieldSizes,Fintype.card_fin,sub_sub_cancel]
    exact cl.fieldValue
  rw [rank_dual,rankValue,nm.rankSizes,Fintype.card_fin,sub_sub_cancel]
  exact cl.rankValue

section positive
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}

/-- The optimum is positive exactly when some profile makes all forms positive. -/
theorem best_pos (q : Fin (m+1) → Finset V →₀ ℚ) {K : Set (Table V)} (c : IsClosed K)
    (p : K ⊆ polymatroids V) (ne : (unit K).Nonempty)
    (s : ∀ h ∈ K, ∀ r : ℝ, 0 ≤ r → r • h ∈ K) :
    0 < best q K ↔ ∃ h ∈ K, ∀ i, 0 < form (q i) h := by
  obtain ⟨⟨k,hk,ek⟩,ub⟩ := best_max q c p ne
  constructor
  · intro h
    rw [← ek] at h
    exact ⟨k,hk.1,fun i => h.trans_le (inf'_le _ (mem_univ i))⟩
  rintro ⟨h,hK,pos⟩
  obtain ⟨z,mo,_⟩ := p hK
  have hu : 0 < h univ := by
    refine lt_of_le_of_ne (z ▸ mo (empty_subset _)) fun e => ?_
    have all : ∀ A, h A = 0 :=
      fun A => le_antisymm (e ▸ mo (subset_univ A)) (z ▸ mo (empty_subset A))
    have := pos 0
    simp [form,all] at this
  have u : (h univ)⁻¹ • h ∈ unit K :=
    ⟨s h hK _ (inv_nonneg.mpr hu.le),by simp [hu.ne']⟩
  refine lt_of_lt_of_le ?_ (ub ⟨_,u,rfl⟩)
  refine (lt_inf'_iff _).mpr fun i _ => ?_
  have e : form (q i) ((h univ)⁻¹ • h) = (h univ)⁻¹ * form (q i) h := by
    simp only [form,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun A _ => by ring
  rw [e]
  exact mul_pos (inv_pos.mpr hu) (pos i)

omit [Fintype V] in
/-- All four families are closed under nonnegative scaling. -/
theorem families_scale :
    (∀ h ∈ entropic V, ∀ r : ℝ, 0 ≤ r → r • h ∈ entropic V) ∧
    (∀ (F : Type) [Field F], ∀ h ∈ linear F V, ∀ r : ℝ, 0 ≤ r → r • h ∈ linear F V) ∧
    (∀ h ∈ fields V, ∀ r : ℝ, 0 ≤ r → r • h ∈ fields V) ∧
    (∀ h ∈ polymatroids V, ∀ r : ℝ, 0 ≤ r → r • h ∈ polymatroids V) := by
  refine ⟨fun h k r n => closed_scale k n,fun F _ h k r n => closed_scale k n,
    fun h k r n => ?_,fun h k r n => poly_scale k n⟩
  refine map_mem_closure (continuous_const_smul r) k ?_
  rintro g ⟨F,i,j,hg⟩
  exact ⟨F,i,j,closed_scale hg n⟩

omit [DecidableEq V] [Fintype V] in
theorem form_sub (a b : Finset V →₀ ℚ) (h : Table V) : form (a - b) h = form a h - form b h := by
  classical
  change (a - b).sum (fun A x => (x:ℝ) * h A) =
    a.sum (fun A x => (x:ℝ) * h A) - b.sum fun A x => (x:ℝ) * h A
  exact Finsupp.sum_sub_index fun A x y => by push_cast; ring

omit [DecidableEq V] [Fintype V] in
theorem form_single (A : Finset V) (x : ℚ) (h : Table V) :
    form (Finsupp.single A x) h = x * h A := by
  change (Finsupp.single A x).sum (fun A x => (x:ℝ) * h A) = _
  exact Finsupp.sum_single_index (by simp)

/-- For a rational target z on selected sets S there is a list of forms for which -R_K is the
least maximum absolute error on S over the normalized profiles in K. -/
theorem distance {S : Finset (Finset V)} (ne : S.Nonempty) (z : Finset V → ℚ) :
    ∃ (m : ℕ) (q : Fin (m+1) → Finset V →₀ ℚ), ∀ K : Set (Table V), IsClosed K →
      K ⊆ polymatroids V → (unit K).Nonempty →
        IsLeast ((fun h => S.sup' ne fun A => |h A - (z A : ℝ)|) '' unit K) (-best q K) := by
  obtain ⟨A₀,h₀⟩ := ne
  have pos : 0 < Fintype.card (S × Bool) := Fintype.card_pos_iff.mpr ⟨⟨A₀,h₀⟩,true⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let e : Fin (m+1) ≃ S × Bool := (Fintype.equivFinOfCardEq hm).symm
  let r (p : S × Bool) : Finset V →₀ ℚ :=
    if p.2 then Finsupp.single p.1.1 1 - Finsupp.single univ (z p.1)
    else Finsupp.single univ (z p.1) - Finsupp.single p.1.1 1
  have val (h : Table V) (one : h univ = 1) (p : S × Bool) :
      form (r p) h = if p.2 then h p.1 - z p.1 else z p.1 - h p.1 := by
    simp only [r]
    split <;> simp [form_sub,form_single,one]
  have key (h : Table V) (one : h univ = 1) :
      least (fun i => r (e i)) h = -(S.sup' ⟨A₀,h₀⟩ fun A => |h A - (z A : ℝ)|) := by
    refine le_antisymm ?_ (le_inf' _ _ fun i _ => ?_)
    · obtain ⟨A,hA,eA⟩ := exists_mem_eq_sup' ⟨A₀,h₀⟩ fun A => |h A - (z A : ℝ)|
      rw [eA]
      have low (b : Bool) : least (fun i => r (e i)) h ≤ form (r (⟨A,hA⟩,b)) h := by
        have := inf'_le (fun i => form (r (e i)) h) (mem_univ (e.symm (⟨A,hA⟩,b)))
        rwa [Equiv.apply_symm_apply] at this
      rcases abs_cases (h A - z A) with ⟨k,_⟩ | ⟨k,_⟩
      · have := low false
        rw [val h one] at this
        simp only [Bool.false_eq_true,if_false] at this
        linarith
      have := low true
      rw [val h one] at this
      simp only [if_true] at this
      linarith
    have up := le_sup' (fun A => |h A - (z A : ℝ)|) (e i).1.2
    rw [val h one]
    have := abs_le.mp up
    split <;> linarith [this.1,this.2]
  refine ⟨m,fun i => r (e i),fun K cl po nK => ?_⟩
  obtain ⟨⟨k,hk,ek⟩,ub⟩ := best_max (fun i => r (e i)) cl po nK
  constructor
  · refine ⟨k,hk,?_⟩
    rw [← ek,key k hk.2,neg_neg]
  rintro _ ⟨h,hh,rfl⟩
  have := ub ⟨h,hh,rfl⟩
  rw [key h hh.2] at this
  exact neg_le.mp this

end positive
end EntGraph
#print axioms EntGraph.share_replacement
#print axioms EntGraph.best_pos
#print axioms EntGraph.families_scale
#print axioms EntGraph.distance
