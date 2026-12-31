import ValueCode
import ValueSpace
import SpaceBound
import ValueRank

/-! Theorem 1. One graph and one affine map serve the four families. -/
noncomputable section
open Finset
namespace EntGraph

namespace Lift.Clean
variable {α : Type} [DecidableEq α] {l : Lift α}

/-- Lemma 3 for linear codes over varying finite fields. -/
theorem fieldValue (a : l.Clean) : EntGraph.fieldValue l.vertices l.jobs =
    (l.old.card - (l.M.card:ℝ)) + EntGraph.fieldValue l.M l.old := by
  refine shift_sup (fieldSizes_bdd _ _) ⟨_,fieldSizes_zero _ _⟩ ?_ ?_
  · rintro r ⟨F,i,j,h⟩
    have _ := Fintype.ofFinite F
    refine (space_upper a.toOnGround h).trans (add_le_add le_rfl ?_)
    exact csSup_le ⟨_,spaceSizes_zero _ _⟩ fun x hx => le_csSup (fieldSizes_bdd _ _) ⟨F,i,j,hx⟩
  rintro r ⟨F,i,j,h⟩
  have _ := Fintype.ofFinite F
  exact ⟨F,i,j,space_lower a h⟩
end Lift.Clean

namespace Compile
variable {V : Type} {m : ℕ}

/-- The common denominator of all coefficients. -/
def denominator (q : Fin (m+1) → Finset V →₀ ℚ) : ℕ := ∏ i, ∏ A ∈ (q i).support, (q i A).den

/-- The integer coefficients, without the empty set. -/
def cleared [DecidableEq V] (q : Fin (m+1) → Finset V →₀ ℚ) (i : Fin (m+1)) : Finset V →₀ ℤ :=
  ((q i).erase ∅).mapRange (fun x : ℚ => ((denominator q : ℚ) * x).num) (by simp)

theorem denominator_pos (q : Fin (m+1) → Finset V →₀ ℚ) : 0 < denominator q :=
  prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _

theorem cleared_val [DecidableEq V] (q : Fin (m+1) → Finset V →₀ ℚ) (i : Fin (m+1)) {A : Finset V} (h : A ≠ ∅) :
    ((cleared q i A : ℤ) : ℚ) = denominator q * q i A := by
  rw [cleared,Finsupp.mapRange_apply,Finsupp.erase_ne h]
  by_cases s : A ∈ (q i).support
  · have d : (q i A).den ∣ denominator q :=
      (dvd_prod_of_mem (fun A => (q i A).den) s).trans
        (dvd_prod_of_mem (fun i => ∏ A ∈ (q i).support, (q i A).den) (mem_univ i))
    obtain ⟨e,he⟩ := d
    have k : (denominator q : ℚ) * q i A = (((q i A).num * e : ℤ) : ℚ) := by
      rw [he]
      push_cast
      have := Rat.mul_den_eq_num (q i A)
      linear_combination (e:ℚ) * this
    rw [k,Rat.num_intCast]
  rw [Finsupp.notMem_support_iff.mp s]
  simp

theorem whole_cleared [DecidableEq V] (q : Fin (m+1) → Finset V →₀ ℚ) (i : Fin (m+1)) {h : Table V}
    (z : h ∅ = 0) : whole (cleared q i) h = denominator q * form (q i) h := by
  have s : (cleared q i).support ⊆ (q i).support := by
    intro A hA
    rw [Finsupp.mem_support_iff] at hA ⊢
    intro k
    apply hA
    by_cases e : A = ∅
    · simp [cleared,e]
    simp [cleared,Finsupp.erase_ne e,k]
  rw [whole,form,mul_sum]
  rw [sum_subset s fun A _ hA => by rw [Finsupp.notMem_support_iff.mp hA]; simp]
  refine sum_congr rfl fun A _ => ?_
  by_cases e : A = ∅
  · rw [e,z,mul_zero,mul_zero,mul_zero]
  have := cleared_val q i e
  have k : ((cleared q i A : ℤ) : ℝ) = denominator q * (q i A : ℝ) := by exact_mod_cast this
  rw [k,mul_assoc]

variable [DecidableEq V] [Fintype V] (q : Fin (m+1) → Finset V →₀ ℚ)

/-- The storage value of the program for a family that meets its bound. -/
theorem value_eq {K : Set (Table V)} {Y : Set ℝ} (cl : IsClosed K) (poly : K ⊆ polymatroids V)
    (ne : (unit K).Nonempty) (bdd : BddAbove Y) (nY : Y.Nonempty)
    (up : ∀ R, (∀ k ∈ unit K, ∃ i, whole (cleared q i) k ≤ R) → ∀ r ∈ Y,
      r ≤ Rate (bits (cleared q)) (cap (cleared q)) (top (cleared q)) R)
    (low : ∀ k ∈ unit K, ∀ y, (∀ r ∈ Y, r ≤ y) → ∀ T,
      k ∈ closure (Usable (cleared q) y (T+1))) :
    sSup Y = Rate (bits (cleared q)) (cap (cleared q)) (top (cleared q))
      (denominator q * best q K) := by
  have d0 : (0:ℝ) < denominator q := by exact_mod_cast denominator_pos q
  obtain ⟨⟨k,hk,ek⟩,ub⟩ := best_max q cl poly ne
  refine le_antisymm (csSup_le nY (up _ fun g hg => ?_)) ?_
  · obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' (univ_nonempty (α:=Fin (m+1))) fun i => form (q i) g
    refine ⟨i,?_⟩
    rw [whole_cleared q i (poly hg.1).1]
    refine mul_le_mul_of_nonneg_left ?_ d0.le
    rw [← hi]
    exact ub ⟨g,hg,rfl⟩
  obtain ⟨i,hi⟩ := value_ge hk.2 (low k hk (sSup Y) fun r hr => le_csSup bdd hr)
  refine le_trans ?_ hi
  rw [whole_cleared q i (poly hk.1).1]
  have a : best q K ≤ form (q i) k := by
    rw [← ek]
    exact inf'_le _ (mem_univ i)
  unfold Rate
  have := mul_le_mul_of_nonneg_left a d0.le
  gcongr

/-- a = 2m - 1 - k - N/D with m the number of coordinates before the replacement. -/
def constA : ℚ := 2 * (program (cleared q)).nodes.card - 1 - cap (cleared q) -
  top (cleared q) / 2^bits (cleared q)
/-- b = d/D. -/
def constB : ℚ := denominator q / 2^bits (cleared q)

omit [Fintype V] in
theorem constB_pos : 0 < constB q :=
  div_pos (by exact_mod_cast denominator_pos q) (by positivity)

/-- The value transfer from the program to a graph. -/
theorem transfer {rate old new B : ℝ} (l : (graph (cleared q)).Clean)
    (dual : rate = (graph (cleared q)).vertices.card - new)
    (shift : new = ((graph (cleared q)).old.card - ((graph (cleared q)).M.card:ℝ)) + old)
    (val : old = Rate (bits (cleared q)) (cap (cleared q)) (top (cleared q))
      (denominator q * B)) : rate = constA q - constB q * B := by
  have s : ((graph (cleared q)).vertices.card : ℝ) =
      (graph (cleared q)).M.card + (graph (cleared q)).old.card := by exact_mod_cast l.size
  have e : (graph (cleared q)).M = (program (cleared q)).nodes := rfl
  rw [dual,shift,val,s,e,Rate,constA,constB]
  push_cast
  ring

end Compile

open Compile
/-- The four affine identities of Theorem 1 for the compiled graph, on vertices 0, ..., n-1. -/
theorem main {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] {m : ℕ}
    (q : Fin (m+1) → Finset V →₀ ℚ) :
    ∃ (n : ℕ) (G : Fin n → Finset (Fin n)),
      n = (graph (cleared q)).vertices.card ∧ (∀ v, v ∉ G v) ∧
      codeRate G = constA q - constB q * best q (entropic V) ∧
      (∀ (F : Type) [Field F] [Finite F],
        linearRate F G = constA q - constB q * best q (linear F V)) ∧
      fieldRate G = constA q - constB q * best q (fields V) ∧
      shannonRate G = constA q - constB q * best q (polymatroids V) := by
  have l := graph_clean (cleared q)
  obtain ⟨f,G,nm,loop⟩ := l.names
  refine ⟨_,G,rfl,loop,?_,?_,?_,?_⟩
  · refine transfer q l ?_ l.setValue ?_
    · rw [code_dual,setValue,nm.setSizes,Fintype.card_fin]
      rfl
    exact value_eq q isClosed_closure entropic_poly entropic_unit (setSizes_bdd _ _)
      ⟨_,setSizes_zero program_ground⟩ (fun R hR r hr => code_bound hR entropic_unit hr)
      fun k hk y hy T => code_dense hk hy T
  · intro F _ _
    have _ := Fintype.ofFinite F
    refine transfer q l ?_ (l.spaceValue F) ?_
    · rw [linear_dual,spaceValue,nm.spaceSizes,Fintype.card_fin]
      rfl
    exact value_eq q isClosed_closure (linearCone_poly F) (linear_unit F) (spaceSizes_bdd _ _)
      ⟨_,spaceSizes_zero _ _⟩ (fun R hR r hr => space_bound hR (linear_unit F) hr)
      fun k hk y hy T => space_dense hk hy T
  · refine transfer q l ?_ l.fieldValue ?_
    · rw [field_dual,fieldValue,nm.fieldSizes,Fintype.card_fin]
      rfl
    refine value_eq q isClosed_closure fields_poly fields_unit (fieldSizes_bdd _ _)
      ⟨_,fieldSizes_zero _ _⟩ ?_ ?_
    · rintro R hR r ⟨F,i,j,hr⟩
      refine space_bound (F:=F) (fun k hk => hR k ⟨subset_closure ⟨F,i,j,hk.1⟩,hk.2⟩)
        (linear_unit F) hr
    intro k hk y hy T
    refine closure_minimal ?_ isClosed_closure (dense_section univ ?_ hk.1 hk.2)
    · rintro g ⟨⟨F,i,j,hg⟩,one⟩
      exact space_dense (F:=F) ⟨hg,one⟩ (fun r hr => hy r ⟨F,i,j,hr⟩) T
    rintro g ⟨F,i,j,hg⟩ pos
    rw [norm_smul]
    exact ⟨F,i,j,closed_scale hg (inv_nonneg.mpr pos.le)⟩
  refine transfer q l ?_ l.rankValue ?_
  · rw [rank_dual,rankValue,nm.rankSizes,Fintype.card_fin]
    rfl
  exact value_eq q poly_closed (fun _ h => h) poly_unit (rankSizes_bdd _ _)
    ⟨_,rankSizes_zero _ _⟩ (fun R hR r hr => rank_bound hR poly_unit hr)
    fun k hk y hy T => rank_dense hk hy T

end EntGraph
#print axioms EntGraph.main
