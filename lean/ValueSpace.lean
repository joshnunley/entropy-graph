import Optimum
import RealSpace
import Relabel

/-! Linear codes reach the bound of the linear family of their field. -/
noncomputable section
open Finset Filter Topology Module
namespace EntGraph
open Node

theorem kernel_sites {V I F S A : Type} [Field F] [AddCommGroup S] [Module F S] [AddCommGroup A]
    [Module F A] (c : Node V I → S →ₗ[F] A) (B : Finset V) :
    kernel c (sites B) = kernel (fun v => c (.site v)) B := by
  ext x
  rw [mem_kernel,mem_kernel]
  constructor
  · exact fun h v hv => h _ (mem_sites.mpr ⟨v,hv,rfl⟩)
  intro h a ha
  obtain ⟨v,hv,rfl⟩ := mem_sites.mp ha
  exact h v hv

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} {c : Fin (m+1) → Finset V →₀ ℤ}

/-- A power of a linear code realizes its normalized profile exactly. -/
theorem space_dense {F : Type} [Field F] {k : Table V} (hk : k ∈ unit (linear F V)) {y : ℝ}
    (hy : ∀ r ∈ spaceSizes F (program c).nodes (program c).jobs, r ≤ y) (T : ℕ) :
    k ∈ closure (Usable c y (T+1)) := by
  obtain ⟨hk,one⟩ := hk
  refine closure_minimal ?_ isClosed_closure (dense_section univ (fun f hf pos => ?_) hk one)
  swap
  · rw [norm_smul]
    exact cone_scale hf (inv_nonneg.mpr pos.le)
  rintro _ ⟨⟨r,_,_,⟨n,C,rfl⟩,rfl⟩,one⟩
  obtain ⟨t₀,x,all,dim⟩ := linear_code n C
  have one' : r * finrank F C = 1 := by
    rw [← all,← dim]
    exact one
  have D0 : 0 < finrank F C := Nat.pos_of_ne_zero fun h => by simp [h] at one'
  let t := (T+1) * finrank F C
  have ht : T + 1 ≤ t := Nat.le_mul_of_pos_right _ D0
  have pos : (0:ℝ) < t := by exact_mod_cast (Nat.succ_pos T).trans_le ht
  let S := Fin (T+1) → C
  have dS : finrank F S = t := by
    change finrank F (Fin (T+1) → C) = _
    rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  let x' : V → S →ₗ[F] (Fin (T+1) → Fin t₀ → F) := power (T+1) x
  -- rename the letters
  have ex (v : V) : ∃ e : S →ₗ[F] (Fin t → F), LinearMap.ker e = LinearMap.ker (x' v) := by
    obtain ⟨j,hj⟩ : ∃ j : LinearMap.range (x' v) →ₗ[F] (Fin t → F), Function.Injective j := by
      refine embed ?_
      rw [finrank_fin_fun,← dS]
      exact LinearMap.finrank_range_le _
    refine ⟨j.comp (x' v).rangeRestrict,?_⟩
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hj),
      LinearMap.ker_rangeRestrict]
  choose b hb using ex
  let d : Node V (Fin (m+1)) → S →ₗ[F] (Fin t → F) := spread Node.site 0 b
  have inj : Function.Injective (Node.site : V → Node V (Fin (m+1))) := fun _ _ h => Node.site.inj h
  have dv : (fun v => d (.site v)) = b := funext fun v => spread_val inj _ _ v
  have big : (finrank F (Fin t → F) : ℝ) ≤ t := by simp
  have val (B : Finset V) : spaceRank d pos big (sites B) = r * dimOn x B := by
    have k : kernel b B = kernel x' B := by
      ext z
      simp only [mem_kernel,← LinearMap.mem_ker,hb]
    have e : dimOn d (sites B) = (T+1) * dimOn x B := by
      rw [← power_dim,dimOn,dimOn,kernel_sites,dv,k]
    rw [spaceRank_val,e]
    have t1 : ((T+1:ℕ):ℝ) ≠ 0 := by positivity
    have d1 : (finrank F C : ℝ) ≠ 0 := by exact_mod_cast D0.ne'
    simp only [t]
    rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ t1,div_eq_iff d1]
    linear_combination (-(dimOn x B : ℝ)) * one'
  refine subset_closure ⟨t,spaceRank d pos big,ht,fun B => ?_,?_,fun w P lay => ?_⟩
  · rw [val,← dim]
    rfl
  · rw [val,all,one']
  obtain ⟨r,hr,h⟩ := space_real pos big lay
  exact h.trans (hy r hr)

end Compile
end EntGraph
#print axioms EntGraph.Compile.space_dense
