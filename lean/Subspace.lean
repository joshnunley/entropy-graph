import Storage
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-! Linear storage codes over a field. The states form a space S and
every coordinate is a linear map. Ranks are dimensions of the images. -/
noncomputable section
open Finset Module
namespace EntGraph
variable {α F S A : Type} [Field F] [AddCommGroup S] [Module F S] [AddCommGroup A] [Module F A]

/-- States with zero values on B. -/
def kernel (c : α → S →ₗ[F] A) (B : Finset α) : Submodule F S := ⨅ b ∈ B, LinearMap.ker (c b)

variable {c : α → S →ₗ[F] A} {B C : Finset α}

theorem mem_kernel {x : S} : x ∈ kernel c B ↔ ∀ b ∈ B, c b x = 0 := by
  simp [kernel,Submodule.mem_iInf]

theorem agree_kernel {s x : S} : Agree (fun a => (c a : S → A)) B s x ↔ s - x ∈ kernel c B := by
  simp [mem_kernel,Agree,sub_eq_zero]

theorem kernel_anti (h : C ⊆ B) : kernel c B ≤ kernel c C :=
  fun _ w => mem_kernel.mpr fun b hb => mem_kernel.mp w b (h hb)

theorem kernel_union [DecidableEq α] : kernel c (B ∪ C) = kernel c B ⊓ kernel c C := by
  ext x; simp only [mem_kernel,Submodule.mem_inf,mem_union,or_imp,forall_and]

theorem kernel_empty : kernel c ∅ = ⊤ := by
  ext x; simp [mem_kernel]

theorem obeys_linear {J : Jobs α} : Obeys J (fun a => (c a : S → A)) ↔
    ∀ p ∈ J, ∀ x ∈ kernel c p.2, c p.1 x = 0 := by
  constructor
  · intro o p hp x hx
    have := o p hp x 0 (agree_kernel.mpr (by simpa using hx))
    simpa using this
  intro o p hp s x h
  have := o p hp _ (agree_kernel.mp h)
  rw [map_sub,sub_eq_zero] at this
  exact this

variable [FiniteDimensional F S]

/-- Dimension of the image on the coordinates in B. -/
def dimOn (c : α → S →ₗ[F] A) (B : Finset α) : ℕ := finrank F S - finrank F (kernel c B)

theorem dimOn_cast (c : α → S →ₗ[F] A) (B : Finset α) :
    (dimOn c B : ℝ) = finrank F S - finrank F (kernel c B) := by
  unfold dimOn
  rw [Nat.cast_sub (Submodule.finrank_le _)]

theorem dimOn_mono (h : C ⊆ B) : dimOn c C ≤ dimOn c B :=
  Nat.sub_le_sub_left (Submodule.finrank_mono (kernel_anti h)) _

omit [FiniteDimensional F S] in
theorem dimOn_empty : dimOn c ∅ = 0 := by
  rw [dimOn,kernel_empty,finrank_top,Nat.sub_self]

theorem dimOn_sub [DecidableEq α] (B C : Finset α) :
    dimOn c (B ∪ C) + dimOn c (B ∩ C) ≤ dimOn c B + dimOn c C := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq (kernel c B) (kernel c C)
  have b : finrank F ↥(kernel c B ⊔ kernel c C) ≤ finrank F (kernel c (B ∩ C)) :=
    Submodule.finrank_mono (sup_le (kernel_anti inter_subset_left) (kernel_anti inter_subset_right))
  have d (D : Finset α) := Submodule.finrank_le (kernel c D)
  have d1 := d B
  have d2 := d C
  have d3 := d (B ∪ C)
  have d4 := d (B ∩ C)
  unfold dimOn
  rw [kernel_union] at *
  omega

/-- The image on B is a space of dimension dimOn c B. -/
theorem dimOn_range {T : Type} [AddCommGroup T] [Module F T] (f : S →ₗ[F] T)
    (h : LinearMap.ker f = kernel c B) : finrank F (LinearMap.range f) = dimOn c B := by
  have := f.finrank_range_add_finrank_ker
  rw [h] at this
  unfold dimOn
  omega

theorem dimOn_single [FiniteDimensional F A] (a : α) : dimOn c {a} ≤ finrank F A := by
  have h : LinearMap.ker (c a) = kernel c {a} := by ext x; simp [mem_kernel]
  rw [← dimOn_range (c a) h]
  exact Submodule.finrank_le _

def spaceRank [DecidableEq α] [FiniteDimensional F A] (c : α → S →ₗ[F] A) {w : ℝ} (pos : 0 < w)
    (big : (finrank F A : ℝ) ≤ w) : Rank α where
  val B := dimOn c B / w
  zero := by rw [dimOn_empty]; simp
  mono := fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast dimOn_mono h) pos.le
  sub B C := by
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast dimOn_sub B C) pos.le
  unit a := (div_le_one pos).mpr (le_trans (by exact_mod_cast dimOn_single a) big)

theorem spaceRank_val [DecidableEq α] [FiniteDimensional F A] (c : α → S →ₗ[F] A) {w : ℝ}
    (pos : 0 < w) (big : (finrank F A : ℝ) ≤ w) (B : Finset α) :
    spaceRank c pos big B = dimOn c B / w := rfl

theorem spaceRank_valid [DecidableEq α] [FiniteDimensional F A] {c : α → S →ₗ[F] A} {w : ℝ}
    (pos : 0 < w) (big : (finrank F A : ℝ) ≤ w) {J : Jobs α}
    (o : Obeys J (fun a => (c a : S → A))) : Valid (spaceRank c pos big) J := by
  intro q hq
  have e : kernel c ({q.1} ∪ q.2) = kernel c q.2 := by
    rw [kernel_union]
    refine inf_eq_right.mpr fun x hx => mem_kernel.mpr fun b hb => ?_
    rw [mem_singleton.mp hb]
    exact obeys_linear.mp o q hq x hx
  unfold Rank.Gets Rank.cond
  rw [spaceRank_val,spaceRank_val,dimOn,e,← dimOn,sub_self]

theorem embed {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] (h : finrank F V ≤ finrank F W) :
    ∃ e : V →ₗ[F] W, Function.Injective e :=
  ⟨(finBasis F V).constr ℕ (finBasis F W ∘ Fin.castLE h),
    (finBasis F V).injective_constr_of_linearIndependent
      ((finBasis F W).linearIndependent.comp _ (Fin.castLE_injective h))⟩

/-- Direct powers multiply all dimensions. -/
def power (l : ℕ) (c : α → S →ₗ[F] A) (a : α) : (Fin l → S) →ₗ[F] (Fin l → A) :=
  (c a).compLeft (Fin l)

theorem power_kernel (l : ℕ) (c : α → S →ₗ[F] A) (B : Finset α) :
    finrank F (kernel (power l c) B) = l * finrank F (kernel c B) := by
  have m (x : Fin l → S) : x ∈ kernel (power l c) B ↔ ∀ i, x i ∈ kernel c B := by
    simp only [mem_kernel,power]
    constructor
    · intro h i b hb
      exact congrFun (h b hb) i
    intro h b hb
    exact funext fun i => h i b hb
  let e : (kernel (power l c) B) ≃ₗ[F] (Fin l → kernel c B) :=
    { toFun := fun x i => ⟨x.1 i,(m x.1).mp x.2 i⟩
      invFun := fun y => ⟨fun i => y i,(m _).mpr fun i => (y i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq,finrank_pi_fintype]
  simp

theorem power_dim (l : ℕ) (c : α → S →ₗ[F] A) (B : Finset α) :
    dimOn (power l c) B = l * dimOn c B := by
  unfold dimOn
  rw [power_kernel,finrank_pi_fintype,Nat.mul_sub]
  simp

omit [FiniteDimensional F S] in
theorem power_obeys {l : ℕ} {J : Jobs α} (o : Obeys J (fun a => (c a : S → A))) :
    Obeys J (fun a => (power l c a : (Fin l → S) → Fin l → A)) := by
  intro p hp s x h
  exact funext fun i => o p hp _ _ fun b hb => congrFun (h b hb) i

end EntGraph
#print axioms EntGraph.dimOn_sub
#print axioms EntGraph.spaceRank_valid
#print axioms EntGraph.power_dim
