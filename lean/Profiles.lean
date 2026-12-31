import Closure
import Types
import Subspace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! The four families of profiles on a finite set of sites, and the optimum of
a list of forms over their normalized sections. -/
noncomputable section
open Finset Filter Topology Module
namespace EntGraph
variable {V : Type} [DecidableEq V]

/-- Joint entropies, in bits, of finitely many finite-valued random variables. -/
def entropyProfiles (V : Type) : Set (Table V) :=
  {h | ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (p : S → ℝ) (x : V → S → A), Law p ∧
    h = fun B => ent p x B / Real.log 2}

/-- Projection of a product of spaces to the factors in B. -/
def factors (F : Type) [Field F] {V : Type} (n : V → ℕ) (B : Finset V) :
    (∀ v, Fin (n v) → F) →ₗ[F] (∀ b : B, Fin (n b) → F) :=
  LinearMap.pi fun b => LinearMap.proj b.1

/-- Dimensions of the projections of one subspace of a product of spaces over F. -/
def linearProfiles (F : Type) [Field F] (V : Type) : Set (Table V) :=
  {h | ∃ (n : V → ℕ) (C : Submodule F (∀ v, Fin (n v) → F)),
    h = fun B => (finrank F (C.map (factors F n B)) : ℝ)}

/-- Nonnegative multiples. -/
def cone (K : Set (Table V)) : Set (Table V) := {g | ∃ r : ℝ, 0 ≤ r ∧ ∃ h ∈ K, g = r • h}

/-- The almost-entropic cone. -/
def entropic (V : Type) : Set (Table V) := closure (cone (entropyProfiles V))
/-- The closed cone of linear rank profiles over F. -/
def linear (F : Type) [Field F] (V : Type) : Set (Table V) :=
  closure (cone (linearProfiles F V))
/-- The closure of the union of the linear families over all finite fields. -/
def fields (V : Type) : Set (Table V) :=
  closure {h | ∃ (F : Type) (_ : Field F) (_ : Finite F), h ∈ linear F V}
/-- Increasing submodular functions that vanish on the empty set. -/
def polymatroids (V : Type) [DecidableEq V] : Set (Table V) :=
  {h | h ∅ = 0 ∧ Monotone h ∧ ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B}

section poly

theorem poly_closed : IsClosed (polymatroids V) := by
  have a : IsClosed {h : Table V | h ∅ = 0} := isClosed_eq (continuous_apply _) continuous_const
  have b : IsClosed {h : Table V | Monotone h} := by
    simp only [Monotone,Set.ofPred_forall]
    exact isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _)
  have c : IsClosed {h : Table V | ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun A => isClosed_iInter fun B =>
      isClosed_le ((continuous_apply (A ∪ B)).add (continuous_apply (A ∩ B)))
        ((continuous_apply A).add (continuous_apply B))
  exact a.inter (b.inter c)

theorem poly_scale {h : Table V} (k : h ∈ polymatroids V) {r : ℝ} (n : 0 ≤ r) :
    r • h ∈ polymatroids V := by
  obtain ⟨a,b,c⟩ := k
  refine ⟨by simp [a],fun A B e => mul_le_mul_of_nonneg_left (b e) n,fun A B => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (c A B) n

theorem entropy_poly : entropyProfiles V ⊆ polymatroids V := by
  rintro _ ⟨S,A,_,_,p,x,l,rfl⟩
  have k := (Real.log_pos one_lt_two).le
  refine ⟨by simp [l.ent_zero],fun A B e => div_le_div_of_nonneg_right (l.ent_mono e) k,
    fun A B => ?_⟩
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (l.ent_sub inter_subset_left inter_subset_right) k

end poly

omit [DecidableEq V] in
/-- A linear profile is the profile of a linear code on its own space. -/
theorem linear_code [Fintype V] {F : Type} [Field F] (n : V → ℕ) (C : Submodule F (∀ v, Fin (n v) → F)) :
    ∃ (t : ℕ) (c : V → C →ₗ[F] (Fin t → F)), dimOn c univ = finrank F C ∧
      ∀ B, finrank F (C.map (factors F n B)) = dimOn c B := by
  classical
  let t := ∑ v, n v
  have em (v : V) : ∃ e : (Fin (n v) → F) →ₗ[F] (Fin t → F), Function.Injective e := embed (by
    simpa using single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_univ v))
  choose e he using em
  let c : V → C →ₗ[F] (Fin t → F) := fun v => (e v).comp ((LinearMap.proj v).comp C.subtype)
  have ker (B : Finset V) : LinearMap.ker ((factors F n B).comp C.subtype) = kernel c B := by
    ext x
    rw [LinearMap.mem_ker,mem_kernel]
    constructor
    · intro h b hb
      have : x.1 b = 0 := congrFun h ⟨b,hb⟩
      change e b (x.1 b) = 0
      rw [this,map_zero]
    intro h
    exact funext fun b => he b.1 ((h b.1 b.2).trans (map_zero (e b.1)).symm)
  have dim (B : Finset V) : finrank F (C.map (factors F n B)) = dimOn c B := by
    rw [← dimOn_range _ (ker B),LinearMap.range_comp,Submodule.range_subtype]
  refine ⟨t,c,?_,dim⟩
  have : kernel c univ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => Subtype.ext (funext fun v => he v ?_)
    have := mem_kernel.mp hx v (mem_univ v)
    exact this.trans (map_zero (e v)).symm
  rw [dimOn,this,finrank_bot,Nat.sub_zero]

omit [DecidableEq V] in
/-- Every linear code has a linear profile. -/
theorem code_linear {F S : Type} [Field F] [AddCommGroup S] [Module F S] [FiniteDimensional F S]
    {t : ℕ} (c : V → S →ₗ[F] (Fin t → F)) :
    (fun B => (dimOn c B : ℝ)) ∈ linearProfiles F V := by
  let f : S →ₗ[F] (V → Fin t → F) := LinearMap.pi c
  refine ⟨fun _ => t,LinearMap.range f,funext fun B => ?_⟩
  rw [← LinearMap.range_comp,dimOn_range (c:=c) (B:=B)]
  ext x
  rw [LinearMap.mem_ker,mem_kernel]
  exact ⟨fun h b hb => congrFun h ⟨b,hb⟩,fun h => funext fun b => h b.1 b.2⟩

theorem linear_poly [Fintype V] (F : Type) [Field F] : linearProfiles F V ⊆ polymatroids V := by
  rintro _ ⟨n,C,rfl⟩
  obtain ⟨t,c,_,e⟩ := linear_code n C
  simp only [e]
  exact ⟨by simp [dimOn_empty],fun A B h => Nat.cast_le.mpr (dimOn_mono h),
    fun A B => by
      have := dimOn_sub (c:=c) A B
      beta_reduce
      exact_mod_cast this⟩

theorem cone_poly {K : Set (Table V)} (h : K ⊆ polymatroids V) :
    closure (cone K) ⊆ polymatroids V := by
  refine closure_minimal ?_ poly_closed
  rintro _ ⟨r,hr,g,hg,rfl⟩
  exact poly_scale (h hg) hr

theorem entropic_poly : entropic V ⊆ polymatroids V := cone_poly entropy_poly
theorem linearCone_poly [Fintype V] (F : Type) [Field F] : linear F V ⊆ polymatroids V :=
  cone_poly (linear_poly F)
theorem fields_poly [Fintype V] : fields V ⊆ polymatroids V := by
  refine closure_minimal ?_ poly_closed
  rintro h ⟨F,_,_,k⟩
  exact linearCone_poly F k

omit [DecidableEq V] in
theorem cone_scale {K : Set (Table V)} {g : Table V} (h : g ∈ cone K) {r : ℝ} (n : 0 ≤ r) :
    r • g ∈ cone K := by
  obtain ⟨s,hs,k,hk,rfl⟩ := h
  exact ⟨r*s,mul_nonneg n hs,k,hk,(mul_smul _ _ _).symm⟩

omit [DecidableEq V] in
theorem closed_scale {K : Set (Table V)} {g : Table V} (h : g ∈ closure (cone K)) {r : ℝ}
    (n : 0 ≤ r) : r • g ∈ closure (cone K) :=
  map_mem_closure (continuous_const_smul r) h fun _ k => cone_scale k n

omit [DecidableEq V] in
theorem norm_smul (X : Finset V) (h : Table V) : norm X h = (h X)⁻¹ • h := by
  ext A
  simp [norm,div_eq_inv_mul]

/-- The normalized section of a family. -/
def unit [Fintype V] (K : Set (Table V)) : Set (Table V) := {h ∈ K | h univ = 1}

theorem unit_compact [Fintype V] {K : Set (Table V)} (c : IsClosed K) (p : K ⊆ polymatroids V) :
    IsCompact (unit K) := by
  have k : IsCompact (Set.univ.pi fun _ : Finset V => Set.Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine k.of_isClosed_subset (c.inter (isClosed_eq (continuous_apply _) continuous_const)) ?_
  rintro h ⟨a,one⟩ A _
  obtain ⟨z,mo,_⟩ := p a
  exact ⟨z ▸ mo (empty_subset A),(mo (subset_univ A)).trans one.le⟩

/-- The value of a rational form on a profile. -/
def form (q : Finset V →₀ ℚ) (h : Table V) : ℝ := ∑ A ∈ q.support, (q A : ℝ) * h A

/-- The smallest of the forms. -/
def least {m : ℕ} (q : Fin (m+1) → Finset V →₀ ℚ) (h : Table V) : ℝ :=
  univ.inf' univ_nonempty fun i => form (q i) h

/-- R_K, the best value of the smallest form over normalized profiles. -/
def best [Fintype V] {m : ℕ} (q : Fin (m+1) → Finset V →₀ ℚ) (K : Set (Table V)) : ℝ :=
  sSup (least q '' unit K)

omit [DecidableEq V] in
theorem form_cont (q : Finset V →₀ ℚ) : Continuous (form q) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)

/-- The maximum is attained. -/
theorem best_max [Fintype V] {m : ℕ} (q : Fin (m+1) → Finset V →₀ ℚ) {K : Set (Table V)} (c : IsClosed K)
    (p : K ⊆ polymatroids V) (ne : (unit K).Nonempty) :
    IsGreatest (least q '' unit K) (best q K) := by
  have cont : Continuous (least q) :=
    Continuous.finset_inf'_apply univ_nonempty fun i _ => form_cont (q i)
  exact ((unit_compact c p).image cont).isGreatest_sSup (ne.image _)


/-- One fair bit, or one free symbol, copied to every site. -/
def copies (V : Type) [DecidableEq V] : Table V := fun B => if B = ∅ then 0 else 1

theorem copies_entropy : copies V ∈ entropyProfiles V := by
  refine ⟨Bool,Bool,inferInstance,inferInstance,fun _ => 1/2,fun _ s => s,
    ⟨fun _ => by norm_num,by simp⟩,?_⟩
  have l : Law (fun _ : Bool => (1/2:ℝ)) := ⟨fun _ => by norm_num,by simp⟩
  funext B
  unfold copies
  split
  · next h => rw [h,l.ent_zero,zero_div]
  next h =>
  obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr h
  have a (s : Bool) : atom (fun (_ : V) (s : Bool) => s) B s = {s} := by
    ext x
    rw [mem_atom,mem_singleton]
    exact ⟨fun k => (k b hb).symm,fun k _ _ => k.symm⟩
  have := Real.log_pos one_lt_two
  simp only [ent,mass,a,sum_singleton,Fintype.sum_bool]
  rw [one_div,Real.log_inv]
  field_simp
  ring

theorem copies_linear (F : Type) [Field F] : copies V ∈ linearProfiles F V := by
  have k := code_linear (F:=F) (S:=Fin 1 → F) (t:=1) fun _ : V => LinearMap.id
  convert k using 1
  funext B
  unfold copies
  split
  · next h => rw [h,dimOn_empty,Nat.cast_zero]
  next h =>
  obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr h
  have : kernel (fun _ : V => (LinearMap.id : (Fin 1 → F) →ₗ[F] (Fin 1 → F))) B = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx => mem_kernel.mp hx b hb
  rw [dimOn,this,finrank_bot,finrank_fin_fun,Nat.sub_zero,Nat.cast_one]

variable [Fintype V] [Nonempty V]

theorem copies_unit {K L : Set (Table V)} (h : copies V ∈ K) (s : cone K ⊆ L) :
    (unit L).Nonempty :=
  ⟨copies V,s ⟨1,zero_le_one,_,h,(one_smul ℝ _).symm⟩,by simp [copies,univ_nonempty.ne_empty]⟩

theorem entropic_unit : (unit (entropic V)).Nonempty := copies_unit copies_entropy subset_closure
theorem linear_unit (F : Type) [Field F] : (unit (linear F V)).Nonempty :=
  copies_unit (copies_linear F) subset_closure
theorem fields_unit : (unit (fields V)).Nonempty := by
  obtain ⟨h,a,b⟩ := linear_unit (V:=V) (ZMod 2)
  exact ⟨h,subset_closure ⟨ZMod 2,inferInstance,inferInstance,a⟩,b⟩
theorem poly_unit : (unit (polymatroids V)).Nonempty := by
  obtain ⟨h,a,b⟩ := entropic_unit (V:=V)
  exact ⟨h,entropic_poly a,b⟩
end EntGraph
#print axioms EntGraph.best_max
#print axioms EntGraph.linear_code
#print axioms EntGraph.fields_unit
