import Profiles

/-! Linear profiles are entropy profiles up to scale, and independent
coordinates have a normalized profile in every family. -/
noncomputable section
open Finset Module
namespace EntGraph
variable {V : Type}

theorem linear_entropy [Fintype V] {F : Type} [Field F] [Finite F] :
    linearProfiles F V ⊆ cone (entropyProfiles V) := by
  classical
  rintro _ ⟨n,C,rfl⟩
  have _ := Fintype.ofFinite F
  obtain ⟨t,c,_,dim⟩ := linear_code n C
  have _ : Fintype C := Fintype.ofFinite C
  have l2 := Real.log_pos one_lt_two
  have lF : 0 < Real.log (Fintype.card F) :=
    Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
  have e (B : Finset V) : ent (flat C) (fun v => (c v : C → Fin t → F)) B =
      dimOn c B * Real.log (Fintype.card F) := by
    have k : ∀ s, (atom (fun v => (c v : C → Fin t → F)) B s).card =
        Fintype.card (kernel c B) := by
      intro s
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x => ⟨s - x,agree_kernel.mp (mem_atom.mp x.2)⟩,
        fun y => ⟨s - y,mem_atom.mpr (agree_kernel.mpr (by simp))⟩,fun x => ?_,fun y => ?_⟩
      · exact Subtype.ext (sub_sub_cancel _ _)
      exact Subtype.ext (sub_sub_cancel _ _)
    rw [flat_ent k,Module.card_eq_pow_finrank (K:=F) (V:=C),
      Module.card_eq_pow_finrank (K:=F) (V:=kernel c B),Nat.cast_pow,Nat.cast_pow,Real.log_pow,
      Real.log_pow,dimOn_cast]
    ring
  refine ⟨Real.log 2 / Real.log (Fintype.card F),by positivity,_,
    ⟨C,Fin t → F,inferInstance,inferInstance,flat C,fun v => c v,flat_law,rfl⟩,?_⟩
  funext B
  rw [Pi.smul_apply,smul_eq_mul,e,dim]
  field_simp

theorem linear_entropic [Fintype V] (F : Type) [Field F] [Finite F] :
    linear F V ⊆ entropic V := by
  refine closure_mono ?_
  rintro _ ⟨r,hr,h,hh,rfl⟩
  exact cone_scale (linear_entropy hh) hr

theorem linear_fields (F : Type) [Field F] [Finite F] : linear F V ⊆ fields V :=
  fun _ h => subset_closure ⟨F,inferInstance,inferInstance,h⟩

theorem fields_entropic [Fintype V] : fields V ⊆ entropic V := by
  refine closure_minimal ?_ isClosed_closure
  rintro h ⟨F,_,_,k⟩
  exact linear_entropic F k

/-- The profile of independent coordinates of equal size. -/
def free (V : Type) [Fintype V] : Table V := fun B => B.card / Fintype.card V

theorem free_linear [Fintype V] [Nonempty V] (F : Type) [Field F] : free V ∈ unit (linear F V) := by
  have pos : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine ⟨subset_closure ⟨(Fintype.card V : ℝ)⁻¹,by positivity,_,⟨fun _ => 1,⊤,rfl⟩,?_⟩,?_⟩
  · funext B
    have on : LinearMap.range (factors F (fun _ : V => 1) B) = ⊤ := by
      classical
      refine LinearMap.range_eq_top.mpr fun y => ⟨fun v => if h : v ∈ B then y ⟨v,h⟩ else 0,?_⟩
      funext b
      simp [factors]
    rw [Pi.smul_apply,smul_eq_mul,Submodule.map_top,on,finrank_top]
    simp [free,div_eq_inv_mul,finrank_pi_fintype]
  simp [free,pos.ne']

theorem free_fields [Fintype V] [Nonempty V] : free V ∈ unit (fields V) :=
  ⟨linear_fields (ZMod 2) (free_linear (ZMod 2)).1,(free_linear (ZMod 2)).2⟩

theorem free_entropic [Fintype V] [Nonempty V] : free V ∈ unit (entropic V) :=
  ⟨fields_entropic free_fields.1,free_fields.2⟩

theorem free_poly [Fintype V] [Nonempty V] [DecidableEq V] : free V ∈ unit (polymatroids V) :=
  ⟨entropic_poly free_entropic.1,free_entropic.2⟩

end EntGraph
#print axioms EntGraph.linear_entropic
#print axioms EntGraph.fields_entropic
#print axioms EntGraph.free_poly
