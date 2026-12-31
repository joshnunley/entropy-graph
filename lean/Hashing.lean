import Subspace

/-! Repair of an approximate linear code. A linear map with few outputs
per coordinate separates all differences that the requests leave open. -/
noncomputable section
open Finset Module
namespace EntGraph
variable {F : Type} [Field F] [Fintype F]

section one
variable {A : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]

theorem annihilate {x : A} (ne : x ≠ 0) (r : ℕ) :
    Fintype.card F ^ r * Nat.card {L : A →ₗ[F] (Fin r → F) // L x = 0} ≤
      Nat.card (A →ₗ[F] (Fin r → F)) := by
  have _ : Finite A := Module.finite_of_finite F
  have _ : Finite (A →ₗ[F] (Fin r → F)) := Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨φ,hφ⟩ : ∃ φ : Dual F A, φ x ≠ 0 := by
    by_contra h
    push Not at h
    exact ne ((Module.forall_dual_apply_eq_zero_iff F x).mp h)
  have e : Fintype.card F ^ r = Nat.card (Fin r → F) := by simp
  rw [e,← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun p : (Fin r → F) × {L : A →ₗ[F] (Fin r → F) // L x = 0} => p.2.1 + φ.smulRight p.1) ?_
  rintro ⟨u,L,hL⟩ ⟨v,K,hK⟩ h
  have h1 : L + φ.smulRight u = K + φ.smulRight v := h
  have h2 := LinearMap.congr_fun h1 x
  simp only [LinearMap.add_apply,hL,hK,zero_add,LinearMap.smulRight_apply] at h2
  have uv : u = v := smul_right_injective _ hφ h2
  subst uv
  have : L = K := add_right_cancel h1
  subst this
  rfl

theorem separate {ι : Type} (E : Finset ι) (D : ι → Submodule F A) (d : ι → ℕ) (r : ℕ)
    (hd : ∀ e ∈ E, finrank F (D e) = d e)
    (room : ∀ e ∈ E, E.card * Fintype.card F ^ d e ≤ Fintype.card F ^ r) :
    ∃ L : A →ₗ[F] (Fin r → F), ∀ e ∈ E, ∀ x ∈ D e, L x = 0 → x = 0 := by
  classical
  have _ : Finite A := Module.finite_of_finite F
  have _ : Finite (A →ₗ[F] (Fin r → F)) := Finite.of_injective _ DFunLike.coe_injective
  have _ := Fintype.ofFinite A
  have _ := Fintype.ofFinite (A →ₗ[F] (Fin r → F))
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0,by simp⟩
  by_contra no
  push Not at no
  let bad (x : A) : Finset (A →ₗ[F] (Fin r → F)) := univ.filter fun L => L x = 0
  have cover : (univ : Finset (A →ₗ[F] (Fin r → F))) ⊆
      E.biUnion fun e => ((univ.filter fun x => x ∈ D e).erase 0).biUnion bad := by
    intro L _
    obtain ⟨e,he,x,hx,h0,hn⟩ := no L
    exact mem_biUnion.mpr ⟨e,he,mem_biUnion.mpr ⟨x,mem_erase.mpr
      ⟨hn,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,mem_filter.mpr ⟨mem_univ _,h0⟩⟩⟩
  have H := card_le_card cover
  have q : 0 < Fintype.card F := Fintype.card_pos
  have badsize (x : A) (hx : x ≠ 0) : Fintype.card F ^ r * (bad x).card ≤
      Fintype.card (A →ₗ[F] (Fin r → F)) := by
    have := annihilate (F:=F) hx r
    rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype] at this
  have dsize (e : ι) (he : e ∈ E) :
      ((univ.filter fun x => x ∈ D e).erase 0).card + 1 = Fintype.card F ^ d e := by
    rw [card_erase_add_one (mem_filter.mpr ⟨mem_univ _,(D e).zero_mem⟩),← hd e he,
      ← Module.card_eq_pow_finrank (K:=F) (V:=D e),Fintype.card_subtype]
  have each (e : ι) (he : e ∈ E) : E.card * (Fintype.card F ^ r *
      (((univ.filter fun x => x ∈ D e).erase 0).biUnion bad).card) +
      E.card * Fintype.card (A →ₗ[F] (Fin r → F)) ≤
      Fintype.card F ^ r * Fintype.card (A →ₗ[F] (Fin r → F)) := by
    have h1 : Fintype.card F ^ r * (((univ.filter fun x => x ∈ D e).erase 0).biUnion bad).card ≤
        ((univ.filter fun x => x ∈ D e).erase 0).card *
          Fintype.card (A →ₗ[F] (Fin r → F)) := by
      refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
      rw [mul_sum]
      refine (sum_le_card_nsmul _ _ _ fun x hx => badsize x (ne_of_mem_erase hx)).trans ?_
      rw [smul_eq_mul]
    have h2 := Nat.mul_le_mul_right (Fintype.card (A →ₗ[F] (Fin r → F))) (room e he)
    rw [← dsize e he] at h2
    nlinarith [Nat.mul_le_mul_left E.card h1]
  have s := sum_le_sum each
  rw [sum_add_distrib,sum_const,sum_const,← mul_sum,← mul_sum] at s
  simp only [smul_eq_mul] at s
  have t := H.trans card_biUnion_le
  rw [card_univ] at t
  have c0 : 0 < E.card := card_pos.mpr hE
  have hom : 0 < Fintype.card (A →ₗ[F] (Fin r → F)) := Fintype.card_pos
  have t2 := Nat.mul_le_mul_left E.card (Nat.mul_le_mul_left (Fintype.card F ^ r) t)
  have : 0 < E.card * (E.card * Fintype.card (A →ₗ[F] (Fin r → F))) := by positivity
  omega

end one

variable {α S A : Type} [DecidableEq α] [AddCommGroup S] [Module F S] [FiniteDimensional F S]
  [AddCommGroup A] [Module F A] [FiniteDimensional F A]

omit [Fintype F] [FiniteDimensional F A] in
theorem open_values (c : α → S →ₗ[F] A) (j : α) (B : Finset α) :
    finrank F ((kernel c B).map (c j)) = dimOn c ({j} ∪ B) - dimOn c B := by
  have a := ((c j).domRestrict (kernel c B)).finrank_range_add_finrank_ker
  have r : LinearMap.range ((c j).domRestrict (kernel c B)) = (kernel c B).map (c j) := by
    ext x; simp
  have k : finrank F (LinearMap.ker ((c j).domRestrict (kernel c B))) =
      finrank F (kernel c ({j} ∪ B)) := by
    have : (LinearMap.ker ((c j).domRestrict (kernel c B))).map (kernel c B).subtype =
        kernel c ({j} ∪ B) := by
      ext x
      simp only [Submodule.mem_map,LinearMap.mem_ker,Submodule.subtype_apply,Subtype.exists,
        LinearMap.domRestrict_apply,mem_kernel,mem_union,mem_singleton]
      constructor
      · rintro ⟨y,hy,h0,rfl⟩ b (rfl | hb)
        · exact h0
        exact hy b hb
      intro h
      exact ⟨x,fun b hb => h b (Or.inr hb),h j (Or.inl rfl),rfl⟩
    rw [← this,Submodule.finrank_map_subtype_eq]
  rw [r,k] at a
  have b1 := Submodule.finrank_le (kernel c B)
  unfold dimOn
  omega

/-- The linear counterpart of binning. -/
theorem hashing (c : α → S →ₗ[F] A) {M : Finset α} {J : Jobs α} (ground : ∀ p ∈ J, p.1 ∈ M)
    {r : α → ℕ} (room : ∀ p ∈ J, J.card * Fintype.card F ^ (dimOn c ({p.1} ∪ p.2) - dimOn c p.2) ≤
      Fintype.card F ^ r p.1) :
    ∃ U : Submodule F S, Obeys J (fun a (s : U) => c a s) ∧
      finrank F S ≤ finrank F U + ∑ j ∈ M, r j := by
  classical
  have pick (j : α) : ∃ L : A →ₗ[F] (Fin (r j) → F), ∀ p ∈ J.filter (fun p => p.1 = j),
      ∀ x ∈ (kernel c p.2).map (c j), L x = 0 → x = 0 := by
    refine separate _ (fun p : α × Finset α => (kernel c p.2).map (c j))
      (fun p => dimOn c ({p.1} ∪ p.2) - dimOn c p.2) _ ?_ ?_
    · intro p hp
      rw [← (mem_filter.mp hp).2]
      exact open_values c _ _
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    rw [← h2]
    exact (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))).trans (room p h1)
  choose L hL using pick
  let f : S →ₗ[F] (∀ j : M, Fin (r j) → F) := LinearMap.pi fun j => (L j).comp (c j)
  refine ⟨LinearMap.ker f,?_,?_⟩
  · intro p hp s x h
    have z (y : LinearMap.ker f) : L p.1 (c p.1 y) = 0 := congrFun y.2 ⟨p.1,ground p hp⟩
    have := hL p.1 p (mem_filter.mpr ⟨hp,rfl⟩) (c p.1 (s - x : S)) ?_ ?_
    · rwa [map_sub,sub_eq_zero] at this
    · exact Submodule.mem_map_of_mem (agree_kernel.mp h)
    rw [map_sub,map_sub,z,z,sub_zero]
  have a := f.finrank_range_add_finrank_ker
  have b := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_pi_fintype] at b
  simp only [finrank_fin_fun] at b
  rw [sum_coe_sort M r] at b
  omega

end EntGraph
#print axioms EntGraph.annihilate
#print axioms EntGraph.separate
#print axioms EntGraph.hashing
