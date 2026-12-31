import ValueSpace

/-! Linear codes over a field obey the bound of its linear family. -/
noncomputable section
open Finset Filter Topology Module
namespace EntGraph
open Node

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} {c : Fin (m+1) → Finset V →₀ ℤ}

/-- Storage subspaces obey the bound of the linear family of their field. -/
theorem space_bound {F : Type} [Field F] {R : ℝ}
    (hR : ∀ k ∈ unit (linear F V), ∃ i, whole (c i) k ≤ R)
    (ne : (unit (linear F V)).Nonempty) {r : ℝ}
    (hr : r ∈ spaceSizes F (program c).nodes (program c).jobs) :
    r ≤ Rate (bits c) (cap c) (top c) R := by
  classical
  obtain ⟨t,C,pos,o,rfl⟩ := hr
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  let d : Node V (Fin (m+1)) → C →ₗ[F] (Fin t → F) := fun a =>
    if h : a ∈ (program c).nodes then (LinearMap.proj (R:=F)
      (φ:=fun _ : (program c).nodes => Fin t → F) ⟨a,h⟩).comp C.subtype else 0
  have dr (a) (x : C) : d a x = read x.1 a := by
    by_cases h : a ∈ (program c).nodes <;> simp [d,read,h]
  have o' : Obeys (program c).jobs (fun a => (d a : C → Fin t → F)) := by
    intro q hq s x h
    refine (dr _ _).trans ((o q hq s x fun b hb => ?_).trans (dr _ _).symm)
    exact (dr _ _).symm.trans ((h b hb).trans (dr _ _))
  have big : (finrank F (Fin t → F) : ℝ) ≤ t := by simp
  let h := spaceRank d t0 big
  have ker : kernel d (program c).nodes = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => Subtype.ext (funext fun a => ?_)
    have := mem_kernel.mp hx a a.2
    rwa [dr,read_mem _ a.2] at this
  have low : (finrank F C : ℝ) / t = h (program c).nodes := by
    rw [spaceRank_val,dimOn,ker,finrank_bot,Nat.sub_zero]
  rw [low]
  refine value_le (linearCone_poly F) ne hR (spaceRank_valid t0 big o') fun p => ?_
  refine subset_closure ⟨(dimOn (fun v => d (.site v)) univ : ℝ)⁻¹,by positivity,_,
    code_linear fun v => d (.site v),?_⟩
  funext A
  have e (B : Finset V) : h (sites B) = dimOn (fun v => d (.site v)) B / t := by
    rw [spaceRank_val,dimOn,kernel_sites]
    rfl
  rw [e] at p
  have p' : (dimOn (fun v => d (.site v)) univ : ℝ) ≠ 0 := by
    intro z
    rw [z,zero_div] at p
    exact lt_irrefl _ p
  rw [e,e]
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp

end Compile
end EntGraph
#print axioms EntGraph.Compile.space_bound
