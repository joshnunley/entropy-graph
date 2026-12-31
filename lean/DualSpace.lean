import Dual

/-! Equation (7) for linear codes over one field and over all finite fields.
A storage subspace is the kernel of a linear broadcast. -/
noncomputable section
open Finset Module
namespace EntGraph
variable {W : Type} [Fintype W] [DecidableEq W] {G : W → Finset W}
variable {F : Type} [Field F]

theorem linear_low {r : ℝ} (h : r ∈ linearRates F G) :
    ∃ x ∈ spaceSizes F univ (arcs G), Fintype.card W - x ≤ r := by
  obtain ⟨t,b,enc,pos,d,rfl⟩ := h
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  let C := LinearMap.ker enc
  let c : W → C →ₗ[F] (Fin t → F) := fun v => (LinearMap.proj v).comp C.subtype
  have o : Obeys (arcs G) (fun v => (c v : C → Fin t → F)) := obeys_arcs.mpr fun v s x a =>
    decodes_iff.mp d v s.1 x.1 ((LinearMap.mem_ker.mp s.2).trans (LinearMap.mem_ker.mp x.2).symm) a
  refine ⟨_,spaceSizes_code arcs_ground o pos (by simp),?_⟩
  have ker : kernel c univ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => Subtype.ext (funext fun v => ?_)
    exact mem_kernel.mp hx v (mem_univ v)
  rw [dimOn,ker,finrank_bot,Nat.sub_zero,sub_le_iff_le_add,← add_div,le_div_iff₀ t0]
  have e : _ + finrank F C = _ := enc.finrank_range_add_finrank_ker
  have l := Submodule.finrank_le (LinearMap.range enc)
  rw [finrank_pi_fintype] at e
  simp only [finrank_fin_fun,sum_const,card_univ,smul_eq_mul] at e l
  have : Fintype.card W * t ≤ b + finrank F C := by omega
  exact_mod_cast this

theorem linear_up {x : ℝ} (h : x ∈ spaceSizes F univ (arcs G)) :
    ∃ r ∈ linearRates F G, r = Fintype.card W - x := by
  obtain ⟨t,C,pos,o,rfl⟩ := h
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  let e : (↥(univ : Finset W) → Fin t → F) ≃ₗ[F] (W → Fin t → F) :=
    LinearEquiv.funCongrLeft F (Fin t → F) (Equiv.subtypeUnivEquiv (fun v => mem_univ v)).symm
  let D : Submodule F (W → Fin t → F) := C.map e.toLinearMap
  have dD : finrank F D = finrank F C := e.finrank_map_eq C
  have q := D.finrank_quotient_add_finrank
  rw [finrank_pi_fintype,dD] at q
  simp only [finrank_fin_fun,sum_const,card_univ,smul_eq_mul] at q
  let b := finrank F ((W → Fin t → F) ⧸ D)
  let f : ((W → Fin t → F) ⧸ D) ≃ₗ[F] (Fin b → F) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [b])
  let enc := f.toLinearMap.comp D.mkQ
  refine ⟨_,⟨t,b,enc,pos,?_,rfl⟩,?_⟩
  · refine decodes_iff.mpr fun v x y h a => ?_
    have m : x - y ∈ D := by
      have : D.mkQ x = D.mkQ y := f.injective h
      exact (Submodule.Quotient.eq D).mp this
    obtain ⟨z,hz,ez⟩ := Submodule.mem_map.mp m
    have zv (u : W) : z ⟨u,mem_univ u⟩ = x u - y u := congrFun ez u
    have := obeys_arcs.mp o v ⟨z,hz⟩ 0 fun u hu => by
      simp only [read_mem _ (mem_univ _)]
      rw [zv,a u hu,sub_self]; rfl
    simp only [read_mem _ (mem_univ _)] at this
    rw [zv] at this
    exact sub_eq_zero.mp this
  have : (b:ℝ) + finrank F C = Fintype.card W * t := by exact_mod_cast q
  rw [eq_sub_iff_add_eq,← add_div,div_eq_iff t0.ne']
  exact this

/-- Equation (7) for linear codes over F. -/
theorem linear_dual : linearRate F G = Fintype.card W - spaceValue F univ (arcs G) :=
  dual_values (spaceSizes_bdd _ _) ⟨_,spaceSizes_zero _ _⟩ (fun _ h => linear_low h)
    fun _ h _ he => by
      obtain ⟨r,hr,e⟩ := linear_up h
      exact ⟨r,hr,by linarith⟩

/-- Normalized dimensions of storage subspaces over all finite fields. -/
def fieldSizes {α : Type} (M : Finset α) (J : Jobs α) : Set ℝ :=
  {r | ∃ (F : Type) (_ : Field F) (_ : Finite F), r ∈ spaceSizes F M J}

def fieldValue {α : Type} (M : Finset α) (J : Jobs α) : ℝ := sSup (fieldSizes M J)

theorem fieldSizes_bdd {α : Type} (M : Finset α) (J : Jobs α) : BddAbove (fieldSizes M J) :=
  ⟨M.card,by rintro _ ⟨F,_,_,h⟩; exact spaceSizes_le h⟩

theorem fieldSizes_zero {α : Type} (M : Finset α) (J : Jobs α) : (0:ℝ) ∈ fieldSizes M J :=
  ⟨ZMod 2,inferInstance,inferInstance,spaceSizes_zero M J⟩

/-- Equation (7) for linear codes over varying finite fields. -/
theorem field_dual : fieldRate G = Fintype.card W - fieldValue univ (arcs G) :=
  dual_values (fieldSizes_bdd _ _) ⟨_,fieldSizes_zero _ _⟩
    (by
      rintro _ ⟨F,i,j,h⟩
      obtain ⟨x,hx,e⟩ := linear_low h
      exact ⟨x,⟨F,i,j,hx⟩,e⟩)
    (by
      rintro _ ⟨F,i,j,h⟩ e he
      obtain ⟨r,hr,q⟩ := linear_up h
      exact ⟨r,⟨F,i,j,hr⟩,by linarith⟩)

end EntGraph
#print axioms EntGraph.linear_dual
#print axioms EntGraph.field_dual
