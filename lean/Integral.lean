import Exact

/-! Forms with integer coefficients given by a table. The parameters, the number of
vertices and the constants become values that a finite computation can check. -/
noncomputable section
open Finset
namespace EntGraph
namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}

/-- The forms with the integer coefficients z i A. -/
def ints (z : Fin (m+1) → Finset V → ℤ) (i : Fin (m+1)) : Finset V →₀ ℚ :=
  Finsupp.equivFunOnFinite.symm fun A => (z i A : ℚ)

/-- The parameters of the paper as computable functions of the table. -/
def minusOf (z : Fin (m+1) → Finset V → ℤ) (i : Fin (m+1)) : ℕ := ∑ A, (-z i A).toNat
def topOf (z : Fin (m+1) → Finset V → ℤ) : ℕ := univ.sup (minusOf z)
def massOf (z : Fin (m+1) → Finset V → ℤ) : ℕ := univ.sup fun i => ∑ A, (z i A).natAbs
def rowsOf (z : Fin (m+1) → Finset V → ℤ) (i : Fin (m+1)) : ℕ :=
  (univ.filter fun A => z i A ≠ 0).card + if minusOf z i < topOf z then 1 else 0
def capOf (z : Fin (m+1) → Finset V → ℤ) (L : ℕ) : ℕ := 1 + 2 * L * univ.sup (rowsOf z)

def countOf (z : Fin (m+1) → Finset V → ℤ) (L : ℕ) (g : ℕ → ℕ → ℕ) (i : Fin (m+1)) : ℕ :=
  ∑ A, (if z i A = 0 then 0 else
      g (if 0 < z i A then Fintype.card V - A.card else A.card) (z i A).natAbs) +
    (if minusOf z i < topOf z then g 0 (topOf z - minusOf z i) else 0) +
    (capOf z L - 2 * L * rowsOf z i)

/-- m, the number of coordinates of the storage problem. -/
def nodesOf (z : Fin (m+1) → Finset V → ℤ) (L : ℕ) : ℕ := Fintype.card V + 1 +
  ∑ i, (countOf z L (fun _ x => wordData L x) i + countOf z L (fun _ x => wordHelp L x) i)

/-- s, the number of requests. -/
def jobsOf (z : Fin (m+1) → Finset V → ℤ) (L : ℕ) : ℕ := Fintype.card V + 1 +
  ∑ i, (countOf z L (fun _ x => wordHelp L x) i + countOf z L (fun a x => wordAsk a L x) i) +
    if m = 0 then 0 else ∑ i, countOf z L (fun _ x => wordData L x) i

variable {z : Fin (m+1) → Finset V → ℤ}

omit [DecidableEq V] in
theorem ints_val (i : Fin (m+1)) (A : Finset V) : ints z i A = z i A := rfl

omit [DecidableEq V] in
theorem denominator_ints : denominator (ints z) = 1 :=
  prod_eq_one fun i _ => prod_eq_one fun A _ => by rw [ints_val]; exact Rat.den_intCast _

theorem cleared_ints (h : ∀ i, z i ∅ = 0) (i : Fin (m+1)) (A : Finset V) :
    cleared (ints z) i A = z i A := by
  by_cases e : A = ∅
  · rw [e,h]
    simp [cleared]
  have := cleared_val (ints z) i e
  rw [denominator_ints,ints_val,Nat.cast_one,one_mul] at this
  exact_mod_cast this

theorem support_sum (h : ∀ i, z i ∅ = 0) (i : Fin (m+1)) (f : Finset V → ℤ → ℕ) :
    ∑ A ∈ (cleared (ints z) i).support, f A (cleared (ints z) i A) =
      ∑ A, if z i A = 0 then 0 else f A (z i A) := by
  have e : (cleared (ints z) i).support = univ.filter fun A => ¬ z i A = 0 := by
    ext A
    rw [Finsupp.mem_support_iff,cleared_ints h,mem_filter]
    exact ⟨fun k => ⟨mem_univ _,k⟩,fun k => k.2⟩
  rw [e,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  rw [cleared_ints h]
  by_cases k : z i A = 0 <;> simp [k]

section values
variable (h : ∀ i, z i ∅ = 0)
include h

theorem minus_ints (i : Fin (m+1)) : minus (cleared (ints z)) i = minusOf z i := by
  rw [minus,support_sum h i fun _ x => (-x).toNat]
  refine sum_congr rfl fun A _ => ?_
  split
  · next k => rw [k]; rfl
  rfl

theorem top_ints : top (cleared (ints z)) = topOf z :=
  sup_congr rfl fun i _ => minus_ints h i

theorem bits_ints {L : ℕ} (pos : 1 ≤ L) (up : massOf z < 2^L)
    (low : L = 1 ∨ 2^(L-1) ≤ massOf z) : bits (cleared (ints z)) = L := by
  have e : (univ.sup fun i => plus (cleared (ints z)) i + minus (cleared (ints z)) i) =
      massOf z := by
    refine sup_congr rfl fun i _ => ?_
    rw [← abs_sum,support_sum h i fun _ x => x.natAbs]
    refine sum_congr rfl fun A _ => ?_
    split
    · next k => rw [k]; rfl
    rfl
  rw [bits,e]
  refine le_antisymm (max_le pos (Nat.size_le.mpr up)) ?_
  rcases low with low | low
  · rw [low]
    exact le_max_left _ _
  have := Nat.lt_size.mpr low
  exact le_trans (by omega) (le_max_right _ _)

theorem tags_ints (i : Fin (m+1)) : (tags (cleared (ints z)) i).length = rowsOf z i := by
  rw [tags,List.length_append,List.length_map,length_toList,rowsOf,minus_ints h,top_ints h,
    card_eq_sum_ones,support_sum h i fun _ _ => 1,card_filter]
  congr 1
  · refine sum_congr rfl fun A _ => ?_
    by_cases k : z i A = 0 <;> simp [k]
  split <;> rfl

variable {L : ℕ} (hL : bits (cleared (ints z)) = L)
include hL

theorem cap_ints : cap (cleared (ints z)) = capOf z L := by
  rw [cap,capOf,hL]
  congr 2
  exact sup_congr rfl fun i _ => tags_ints h i

theorem count_ints (g : ℕ → ℕ → ℕ) (i : Fin (m+1)) :
    rowCount (cleared (ints z)) g i = countOf z L g i := by
  rw [rowCount,countOf,minus_ints h,top_ints h,cap_ints h hL,hL,tags_ints h,
    support_sum h i fun A x => g (if 0 < x then Fintype.card V - A.card else A.card) x.natAbs]

theorem nodes_ints : (program (cleared (ints z))).nodes.card = nodesOf z L := by
  rw [nodes_card,hL,nodesOf]
  simp only [count_ints h hL]

theorem jobs_ints : (program (cleared (ints z))).jobs.card = jobsOf z L := by
  rw [jobs_card,hL,jobsOf]
  simp only [count_ints h hL]

theorem size_ints : (graph (cleared (ints z))).vertices.card = nodesOf z L + jobsOf z L := by
  rw [(graph_clean (cleared (ints z))).size,← nodes_ints h hL,← jobs_ints h hL]
  rfl

theorem constA_ints : constA (ints z) = 2 * nodesOf z L - 1 - capOf z L - topOf z / 2^L := by
  rw [constA,nodes_ints h hL,cap_ints h hL,top_ints h,hL]

omit h in
theorem constB_ints : constB (ints z) = 1 / 2^L := by
  rw [constB,denominator_ints,hL,Nat.cast_one]

end values

omit [DecidableEq V] in
theorem form_ints (i : Fin (m+1)) (h : Table V) :
    form (ints z i) h = ∑ A with z i A ≠ 0, (z i A : ℝ) * h A := by
  have e : (ints z i).support = univ.filter fun A => z i A ≠ 0 := by
    ext A
    rw [Finsupp.mem_support_iff,ints_val,mem_filter,Int.cast_ne_zero]
    exact ⟨fun k => ⟨mem_univ _,k⟩,fun k => k.2⟩
  rw [form,e]
  refine sum_congr rfl fun A _ => ?_
  rw [ints_val,Rat.cast_intCast]

end Compile
end EntGraph
#print axioms EntGraph.Compile.size_ints
#print axioms EntGraph.Compile.constA_ints
#print axioms EntGraph.Compile.form_ints
