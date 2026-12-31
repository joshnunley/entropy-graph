import Subspace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The four storage values of a set M of coordinates with requests J.
Each is a least upper bound of normalized sizes. Unrestricted storage
sets use t-bit letters. Storage subspaces use t field symbols per letter. -/
noncomputable section
open Finset Module
namespace EntGraph
variable {α : Type}

abbrev Bits (t : ℕ) := Fin t → ZMod 2

/-- The letter of a word at a coordinate, and zero outside the ground set. -/
def read {A : Type} [Zero A] {M : Finset α} (x : M → A) (a : α) : A :=
  open scoped Classical in if h : a ∈ M then x ⟨a,h⟩ else 0

theorem read_mem {A : Type} [Zero A] {M : Finset α} (x : M → A) {a : α} (h : a ∈ M) :
    read x a = x ⟨a,h⟩ := by simp [read,h]

structure Ground (M : Finset α) (J : Jobs α) : Prop where
  ground : ∀ p ∈ J, p.1 ∈ M ∧ p.2 ⊆ M

/-- Normalized sizes of nonempty storage sets. -/
def setSizes (M : Finset α) (J : Jobs α) : Set ℝ :=
  {r | ∃ (t : ℕ) (C : Finset (M → Bits t)), 0 < t ∧ C.Nonempty ∧
    Obeys J (fun a (x : C) => read x.1 a) ∧ r = Real.logb 2 C.card / t}

/-- Normalized dimensions of storage subspaces over F. -/
def spaceSizes (F : Type) [Field F] (M : Finset α) (J : Jobs α) : Set ℝ :=
  {r | ∃ (t : ℕ) (C : Submodule F (M → Fin t → F)), 0 < t ∧
    Obeys J (fun a (x : C) => read x.1 a) ∧ r = finrank F C / t}

/-- Total ranks of feasible polymatroids. -/
def rankSizes [DecidableEq α] (M : Finset α) (J : Jobs α) : Set ℝ :=
  {r | ∃ h : Rank α, Valid h J ∧ r = h M}

def setValue (M : Finset α) (J : Jobs α) : ℝ := sSup (setSizes M J)
def spaceValue (F : Type) [Field F] (M : Finset α) (J : Jobs α) : ℝ := sSup (spaceSizes F M J)
def rankValue [DecidableEq α] (M : Finset α) (J : Jobs α) : ℝ := sSup (rankSizes M J)

variable {M : Finset α} {J : Jobs α}

theorem read_agree {A : Type} [Zero A] {S : Type} (f : S → M → A) {B : Finset α} (h : B ⊆ M)
    {s x : S} : Agree (fun a s => read (f s) a) B s x ↔ ∀ b (hb : b ∈ B), f s ⟨b,h hb⟩ = f x ⟨b,h hb⟩ := by
  refine forall_congr' fun b => forall_congr' fun hb => ?_
  simp only [read_mem _ (h hb)]

theorem log_div_log {x : ℝ} (t : ℕ) : Real.logb 2 x / t = Real.log x / (t * Real.log 2) := by
  rw [Real.logb,div_div,mul_comm]

/-- Any code with letters from an alphabet of at most 2^t symbols gives a storage set. -/
theorem setSizes_code (g : Ground M J) {S A : Type} [Fintype S] [Nonempty S] [Fintype A]
    {c : α → S → A} (o : Obeys J c) {t : ℕ} (pos : 0 < t) (small : Fintype.card A ≤ 2^t) :
    Real.logb 2 (words M c).card / t ∈ setSizes M J := by
  classical
  have e : Nonempty (A ↪ Bits t) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simpa [Bits] using small
  obtain ⟨e⟩ := e
  refine ⟨t,(words M c).map ⟨fun w a => e (w a),fun v w h => funext fun a =>
    e.injective (congrFun h a)⟩,pos,?_,?_,by rw [card_map]⟩
  · rw [map_nonempty]
    exact card_pos.mp (words_pos M c)
  rintro p hp ⟨x,hx⟩ ⟨y,hy⟩ h
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  obtain ⟨s,_,rfl⟩ := mem_image.mp hu
  obtain ⟨z,_,rfl⟩ := mem_image.mp hv
  obtain ⟨g1,g2⟩ := g.ground p hp
  have k : Agree c p.2 s z := by
    intro b hb
    have := h b hb
    simp only [read_mem _ (g2 hb)] at this
    exact e.injective this
  simp only [read_mem _ g1]
  exact congrArg e (o p hp s z k)

/-- A storage set as a code whose states are its words. -/
theorem setSizes_iff (g : Ground M J) {r : ℝ} : r ∈ setSizes M J ↔
    ∃ (t : ℕ) (C : Finset (M → Bits t)), 0 < t ∧ C.Nonempty ∧
      (∀ p ∈ J, ∀ x ∈ C, ∀ y ∈ C, (∀ b : M, (b:α) ∈ p.2 → x b = y b) →
        ∀ j : M, (j:α) = p.1 → x j = y j) ∧ r = Real.logb 2 C.card / t := by
  refine exists_congr fun t => exists_congr fun C => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro o p hp x hx y hy h j hj
    obtain ⟨g1,g2⟩ := g.ground p hp
    have := o p hp ⟨x,hx⟩ ⟨y,hy⟩ fun b hb => by
      simp only [read_mem _ (g2 hb)]
      exact h ⟨b,g2 hb⟩ hb
    simp only [read_mem _ g1] at this
    obtain rfl : j = ⟨p.1,g1⟩ := Subtype.ext hj
    exact this
  rintro o p hp ⟨x,hx⟩ ⟨y,hy⟩ h
  obtain ⟨g1,g2⟩ := g.ground p hp
  simp only [read_mem _ g1]
  refine o p hp x hx y hy (fun b hb => ?_) ⟨p.1,g1⟩ rfl
  have := h b hb
  simpa only [read_mem _ b.2] using this

theorem setSizes_le {r : ℝ} (h : r ∈ setSizes M J) : r ≤ M.card := by
  classical
  obtain ⟨t,C,pos,ne,_,rfl⟩ := h
  have k : (0:ℝ) < t := by exact_mod_cast pos
  rw [div_le_iff₀ k,Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast card_pos.mpr ne)]
  have : C.card ≤ (2^t)^M.card := (card_le_univ C).trans (by simp [Bits])
  calc (C.card:ℝ) ≤ ((2^t)^M.card : ℕ) := by exact_mod_cast this
    _ = 2 ^ ((M.card:ℝ)*t) := by
      push_cast
      rw [← pow_mul,mul_comm t,← Real.rpow_natCast]
      push_cast; rfl

theorem setSizes_bdd (M : Finset α) (J : Jobs α) : BddAbove (setSizes M J) :=
  ⟨M.card,fun _ h => setSizes_le h⟩

theorem setSizes_zero (g : Ground M J) : (0:ℝ) ∈ setSizes M J := by
  have := setSizes_code g (S:=Unit) (A:=Unit) (c:=fun _ _ => ()) (fun _ _ _ _ _ => rfl)
    (t:=1) one_pos (by simp)
  have e : (words M (fun (_ : α) (_ : Unit) => ())).card = 1 :=
    le_antisymm ((words_le _).trans (by simp)) (words_pos _ _)
  rwa [e,Nat.cast_one,Real.logb_one,zero_div] at this

theorem rankSizes_bdd [DecidableEq α] (M : Finset α) (J : Jobs α) : BddAbove (rankSizes M J) :=
  ⟨M.card,by rintro _ ⟨h,_,rfl⟩; exact h.bound M⟩

theorem rankSizes_zero [DecidableEq α] (M : Finset α) (J : Jobs α) : (0:ℝ) ∈ rankSizes M J :=
  ⟨⟨fun _ => 0,rfl,fun _ _ _ => le_rfl,fun _ _ => le_rfl,fun _ => zero_le_one⟩,
    fun _ _ => sub_self _,rfl⟩

section spaces
variable {F : Type} [Field F]

/-- The word map of a linear code. -/
def wordMap {S A : Type} [AddCommGroup S] [Module F S] [AddCommGroup A] [Module F A]
    (M : Finset α) (c : α → S →ₗ[F] A) : S →ₗ[F] (M → A) := LinearMap.pi fun a => c a

theorem wordMap_ker {S A : Type} [AddCommGroup S] [Module F S] [AddCommGroup A] [Module F A]
    (M : Finset α) (c : α → S →ₗ[F] A) : LinearMap.ker (wordMap M c) = kernel c M := by
  ext x
  rw [LinearMap.mem_ker,mem_kernel]
  exact ⟨fun h b hb => congrFun h ⟨b,hb⟩,fun h => funext fun b => h b b.2⟩

theorem spaceSizes_code (g : Ground M J) {S A : Type} [AddCommGroup S] [Module F S]
    [FiniteDimensional F S] [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    {c : α → S →ₗ[F] A} (o : Obeys J (fun a => (c a : S → A))) {t : ℕ} (pos : 0 < t)
    (small : finrank F A ≤ t) : (dimOn c M : ℝ) / t ∈ spaceSizes F M J := by
  classical
  obtain ⟨e,he⟩ : ∃ e : A →ₗ[F] (Fin t → F), Function.Injective e := by
    exact embed (by simpa using small)
  let d : α → S →ₗ[F] (Fin t → F) := fun a => e.comp (c a)
  have k (B : Finset α) : kernel d B = kernel c B := by
    ext x
    simp only [mem_kernel,d,LinearMap.comp_apply]
    exact forall_congr' fun b => forall_congr' fun _ => by
      rw [← map_zero e,he.eq_iff]
  refine ⟨t,LinearMap.range (wordMap M d),pos,?_,?_⟩
  · rintro p hp ⟨_,s,rfl⟩ ⟨_,x,rfl⟩ h
    obtain ⟨g1,g2⟩ := g.ground p hp
    simp only [read_mem _ g1]
    refine congrArg e (o p hp s x fun b hb => he ?_)
    have := h b hb
    simp only [read_mem _ (g2 hb)] at this
    exact this
  rw [dimOn_range (c:=d) (B:=M) _ (wordMap_ker M d)]
  unfold dimOn
  rw [k]

theorem spaceSizes_le {r : ℝ} (h : r ∈ spaceSizes F M J) : r ≤ M.card := by
  obtain ⟨t,C,pos,_,rfl⟩ := h
  have k : (0:ℝ) < t := by exact_mod_cast pos
  rw [div_le_iff₀ k]
  have := Submodule.finrank_le C
  rw [finrank_pi_fintype] at this
  simp only [finrank_fin_fun,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at this
  exact_mod_cast this

theorem spaceSizes_bdd (M : Finset α) (J : Jobs α) : BddAbove (spaceSizes F M J) :=
  ⟨M.card,fun _ h => spaceSizes_le h⟩

theorem spaceSizes_zero (M : Finset α) (J : Jobs α) : (0:ℝ) ∈ spaceSizes F M J := by
  refine ⟨1,⊥,one_pos,?_,by simp⟩
  rintro p _ ⟨x,hx⟩ ⟨y,hy⟩ _
  rw [Submodule.mem_bot] at hx hy
  subst hx; subst hy
  rfl

end spaces
end EntGraph
#print axioms EntGraph.setSizes_code
#print axioms EntGraph.setSizes_iff
#print axioms EntGraph.spaceSizes_code
