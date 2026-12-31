import RealCode
import Mathlib.LinearAlgebra.Prod

/-! Linear codes that reach the storage bound of a layout. -/
noncomputable section
open Finset Module
namespace EntGraph
open Node

section linear
variable {α F S A : Type} [DecidableEq α] [Field F] [AddCommGroup S] [Module F S]
  [AddCommGroup A] [Module F A] {w : ℕ} {P : α → Finset (Fin w)}

omit [DecidableEq α] in
theorem finrank_product {T : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F S]
    [FiniteDimensional F T] (p : Submodule F S) (q : Submodule F T) :
    finrank F (p.prod q) = finrank F p + finrank F q := by
  have r : LinearMap.range (p.subtype.prodMap q.subtype) = p.prod q := by
    rw [LinearMap.range_prodMap,Submodule.range_subtype,Submodule.range_subtype]
  rw [← r,LinearMap.finrank_range_of_inj
    (Prod.map_injective.mpr ⟨p.injective_subtype,q.injective_subtype⟩),finrank_prod]

/-- Restriction of a string to some positions. -/
def cut (F : Type) [Field F] {w : ℕ} (U : Finset (Fin w)) : (Fin w → F) →ₗ[F] (U → F) :=
  LinearMap.pi fun i => LinearMap.proj i.1

theorem cut_ker (U : Finset (Fin w)) : w ≤ finrank F (LinearMap.ker (cut F U)) + U.card := by
  have a := (cut F U).finrank_range_add_finrank_ker
  have b := Submodule.finrank_le (LinearMap.range (cut F U))
  simp only [finrank_pi_fintype,finrank_self,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,
    mul_one,Fintype.card_fin] at a b
  omega

/-- The linear version of a base code with a string. -/
def strungMap (X : Finset α) (b : α → S →ₗ[F] A) (r : ∀ a, (P a → F) →ₗ[F] A) (a : α) :
    (S × (Fin w → F)) →ₗ[F] A :=
  if a ∈ X then (b a).comp (LinearMap.fst F _ _)
  else ((r a).comp (cut F (P a))).comp (LinearMap.snd F _ _)

variable {X C D T : Finset α} {b : α → S →ₗ[F] A} {r : ∀ a, (P a → F) →ₗ[F] A}

theorem strungMap_base (h : C ⊆ X) : kernel (strungMap X b r) C = (kernel b C).prod ⊤ := by
  ext z
  simp only [mem_kernel,Submodule.mem_prod,Submodule.mem_top,and_true]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [strungMap,if_pos (h ha)]
  rfl

theorem strungMap_pay (h : Disjoint C X) (inj : ∀ a, Function.Injective (r a))
    {z : S × (Fin w → F)} : z ∈ kernel (strungMap X b r) C ↔ ∀ i ∈ C.biUnion P, z.2 i = 0 := by
  rw [mem_kernel]
  constructor
  · intro a i hi
    obtain ⟨v,hv,hi⟩ := mem_biUnion.mp hi
    have := a v hv
    rw [strungMap,if_neg (disjoint_left.mp h hv)] at this
    exact congrFun (inj v (this.trans (r v).map_zero.symm)) ⟨i,hi⟩
  intro a v hv
  rw [strungMap,if_neg (disjoint_left.mp h hv)]
  have : cut F (P v) z.2 = 0 := funext fun i => a i (mem_biUnion.mpr ⟨v,hv,i.2⟩)
  change r v (cut F (P v) z.2) = 0
  rw [this,map_zero]

theorem strungMap_room [FiniteDimensional F S] (hT : Disjoint T X) (hC : C ⊆ X) (hD : D ⊆ X)
    (inj : ∀ a, Function.Injective (r a)) :
    finrank F (kernel (strungMap X b r) D) + finrank F (kernel b (C ∪ D)) ≤
      finrank F (kernel (strungMap X b r) (T ∪ C ∪ D)) + finrank F (kernel b D) +
        (T.biUnion P).card := by
  have a : finrank F (kernel (strungMap X b r) D) = finrank F (kernel b D) + w := by
    rw [strungMap_base hD,finrank_product,finrank_top,finrank_fin_fun]
  have c : (kernel b (C ∪ D)).prod (LinearMap.ker (cut F (T.biUnion P))) ≤
      kernel (strungMap X b r) (T ∪ C ∪ D) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [union_assoc,kernel_union,Submodule.mem_inf,strungMap_pay hT inj,
      strungMap_base (union_subset hC hD)]
    exact ⟨fun i hi => congrFun (LinearMap.mem_ker.mp hy) ⟨i,hi⟩,hx,trivial⟩
  have d := Submodule.finrank_mono c
  rw [finrank_product] at d
  have e := cut_ker (F:=F) (T.biUnion P)
  omega

end linear

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} {c : Fin (m+1) → Finset V →₀ ℤ}
  {t w : ℕ}

/-- A linear base code and a layout give a storage subspace. -/
theorem space_real {F S : Type} [Field F] [AddCommGroup S] [Module F S] [FiniteDimensional F S]
    {b : Node V (Fin (m+1)) → S →ₗ[F] (Fin t → F)} (pos : (0:ℝ) < t)
    (big : (finrank F (Fin t → F) : ℝ) ≤ t) {P : Node V (Fin (m+1)) → Finset (Fin w)}
    (lay : Layout c (spaceRank b pos big) t w P) :
    ∃ r ∈ spaceSizes F (program c).nodes (program c).jobs,
      spaceRank b pos big (sites univ) + (w:ℝ)/t ≤ r := by
  classical
  have em (a) : ∃ r : (P a → F) →ₗ[F] (Fin t → F), Function.Injective r :=
    embed (by simpa using lay.small a)
  choose r hr using em
  let d := strungMap (sites univ) b r
  have step : ∀ l ∈ loads c, ∃ e, ∀ q ∈ l.jobs, ∀ x ∈ kernel (splice l.help e d) q.2,
      splice l.help e d q.1 x = 0 := by
    intro l hl
    obtain ⟨a1,a2,a3,_,_,_⟩ := loads_inside c l hl
    refine index_space (load_free c hl) ?_
    have room := strungMap_room (F:=F) (b:=b) (data_sites a1) a2 a3 hr
    have pd := lay.paid l hl
    rw [Rank.cond,spaceRank_val,spaceRank_val,← sub_div,mul_div_cancel₀ _ pos.ne',
      dimOn_cast,dimOn_cast] at pd
    have pd' : finrank F (kernel b l.side) + (l.pay.biUnion P).card ≤
        t * l.help.card + finrank F (kernel b (l.base ∪ l.side)) := by
      have : (finrank F (kernel b l.side):ℝ) + (l.pay.biUnion P).card ≤
        t * l.help.card + finrank F (kernel b (l.base ∪ l.side)) := by linarith
      exact_mod_cast this
    rw [finrank_fin_fun,mul_comm l.help.card]
    change finrank F (kernel (strungMap (sites univ) b r) l.side) ≤
      finrank F (kernel (strungMap (sites univ) b r) (l.pay ∪ l.base ∪ l.side)) + _
    omega
  obtain ⟨f,old,ob⟩ := install (Z:=ground c)
    (fun (g : Node V (Fin (m+1)) → (S × (Fin w → F)) →ₗ[F] (Fin t → F)) q =>
      ∀ x ∈ kernel g q.2, g q.1 x = 0)
    (by
      intro g h q h1 h2 o x a
      rw [← h1]
      refine o x (mem_kernel.mpr fun b hb => ?_)
      rw [h2 b hb]
      exact mem_kernel.mp a b hb)
    d (loads c) (loads_apart c) loads_fresh step
  have keep {C : Finset (Node V (Fin (m+1)))} (h : C ⊆ ground c) : kernel f C = kernel d C := by
    ext x
    simp only [mem_kernel]
    exact forall_congr' fun a => forall_congr' fun ha => by rw [old a (h ha)]
  have string {i x} (h : x ∈ kernel f (rowPiece c i).data) : x.2 = 0 := by
    rw [keep ((row_data c i).trans subset_union_left)] at h
    have := (strungMap_pay (data_sites (row_data c i)) hr).mp h
    funext y
    obtain ⟨a,ha,hy⟩ := lay.full i y
    exact this y (mem_biUnion.mpr ⟨a,ha,hy⟩)
  have o : Obeys (program c).jobs (fun a => (f a : (S × (Fin w → F)) → Fin t → F)) := by
    refine obeys_linear.mpr fun q hq x h => ?_
    rcases program_jobs c hq with ⟨l,hl,k⟩ | ⟨i,j,h1,h2,_⟩
    · exact ob l hl q k x h
    rw [h1] at h
    have e := string h
    have m := row_data c j h2
    rw [old _ (mem_union_left _ m)]
    refine mem_kernel.mp ((strungMap_pay (data_sites (singleton_subset_iff.mpr m)) hr).mpr
      fun i _ => ?_) _ (mem_singleton_self _)
    rw [e]; rfl
  refine ⟨_,spaceSizes_code program_ground o (by exact_mod_cast pos) (by simp),?_⟩
  rw [spaceRank_val,← add_div]
  refine div_le_div_of_nonneg_right ?_ pos.le
  have le : kernel f (program c).nodes ≤ (kernel b (sites univ)).prod ⊥ := by
    rintro ⟨x,y⟩ h
    have h1 := kernel_anti (nodes_sites c) h
    rw [keep subset_union_right,strungMap_base (Subset.refl _)] at h1
    exact ⟨h1.1,string (i:=0) (kernel_anti ((row_data c 0).trans (nodes_data c)) h)⟩
  have k := Submodule.finrank_mono le
  rw [finrank_product,finrank_bot,add_zero] at k
  rw [dimOn_cast,dimOn_cast,finrank_prod,finrank_fin_fun]
  have : (finrank F (kernel f (program c).nodes) : ℝ) ≤ finrank F (kernel b (sites univ)) := by
    exact_mod_cast k
  push_cast
  linarith

end Compile
end EntGraph
#print axioms EntGraph.Compile.space_real
