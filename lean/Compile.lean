import Node
import Size
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold

/-! The program of a nonempty list of integer forms. Branch i has one wire
for every set with a nonzero coefficient, one more for the difference of
the negative parts if that is positive, and single units up to a common length. -/
noncomputable section
open Finset
namespace EntGraph
open Node
variable {V I : Type}

/-- The base coordinates of a set of sites. -/
def sites (A : Finset V) : Finset (Node V I) := A.map ⟨Node.site,fun _ _ h => Node.site.inj h⟩

theorem mem_sites {A : Finset V} {a : Node V I} : a ∈ sites A ↔ ∃ v ∈ A, .site v = a := by
  simp only [sites,mem_map]; rfl

namespace Compile
variable (c : I → Finset V →₀ ℤ)

def plus (i : I) : ℕ := ∑ A ∈ (c i).support, (c i A).toNat
def minus (i : I) : ℕ := ∑ A ∈ (c i).support, (-c i A).toNat

variable [Fintype I]
/-- N, the largest negative part. -/
def top : ℕ := univ.sup (minus c)
/-- L, the least positive number of bits with 2^L above all P_i + N_i. -/
def bits : ℕ := max 1 (Nat.size (univ.sup fun i => plus c i + minus c i))

def term (p : Tag V I) : Term (Node V I) :=
  match p.2 with
  | some A => ⟨wire p,sites A,decide (0 < c p.1 A),(c p.1 A).natAbs⟩
  | none => ⟨wire p,∅,false,top c - minus c p.1⟩

/-- The weighted lists of branch i. -/
def tags (i : I) : List (Tag V I) := (c i).support.toList.map (fun A => (i,some A)) ++
  if minus c i < top c then [(i,none)] else []

/-- k = 1 + 2L max r_i. -/
def cap : ℕ := 1 + 2 * bits c * univ.sup fun i => (tags c i).length

def pads (i : I) : List (Node V I × Node V I) :=
  (List.range (cap c - 2 * bits c * (tags c i).length)).map fun j => (.pad i j,.padHelper i j)

def branch (i : I) : Branch (Node V I) := ⟨(tags c i).map (term c),pads c i⟩

variable {c}

omit [Fintype I] in
theorem abs_sum (i : I) : ∑ A ∈ (c i).support, (c i A).natAbs = plus c i + minus c i := by
  rw [plus,minus,← sum_add_distrib]
  exact sum_congr rfl fun A _ => by omega

theorem below (i : I) : plus c i + minus c i < 2^bits c :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos
    ((Nat.size_le_size (le_sup (f:=fun i => plus c i + minus c i) (mem_univ i))).trans
      (le_max_right _ _)))

theorem minus_top (i : I) : minus c i ≤ top c := le_sup (f:=minus c) (mem_univ i)

theorem top_lt [Nonempty I] : top c < 2^bits c := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_sup (univ : Finset I) univ_nonempty (minus c)
  rw [top,h]
  exact (Nat.le_add_left _ _).trans_lt (below i)

theorem tags_row {i : I} {p : Tag V I} (h : p ∈ tags c i) : p.1 = i := by
  unfold tags at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
  split at h
  · rw [List.mem_singleton.mp h]
  simp at h

theorem tags_nodup (i : I) : (tags c i).Nodup := by
  unfold tags
  refine List.nodup_append.mpr ⟨(nodup_toList _).map fun A B h => ?_,by split <;> simp,?_⟩
  · simpa using h
  intro a ha b hb e
  subst e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  split at hb <;> simp at hb

theorem term_wire (p : Tag V I) : (term c p).wire = wire p := by
  obtain ⟨i,_ | A⟩ := p <;> rfl

theorem sum_tags {M : Type} [AddCommMonoid M] (f : Term (Node V I) → M) (i : I) :
    (((tags c i).map (term c)).map f).sum = ∑ A ∈ (c i).support, f (term c (i,some A)) +
      if minus c i < top c then f (term c (i,none)) else 0 := by
  rw [tags,List.map_append,List.map_append,List.sum_append]
  congr 1
  · rw [List.map_map,List.map_map,← sum_map_toList]
    rfl
  split <;> simp

theorem term_good [Fintype V] [DecidableEq V] [DecidableEq I] (p : Tag V I)
    (h : p ∈ tags c p.1) : (term c p).Good (sites univ) (bits c) := by
  obtain ⟨i,_ | A⟩ := p
  · have _ : Nonempty I := ⟨i⟩
    exact ⟨empty_subset _,(Nat.sub_le _ _).trans_lt top_lt⟩
  refine ⟨map_subset_map.mpr (subset_univ A),?_⟩
  change (c i A).natAbs < _
  refine lt_of_le_of_lt ?_ (below i)
  rw [← abs_sum]
  by_cases m : A ∈ (c i).support
  · exact single_le_sum (f:=fun A => (c i A).natAbs) (fun _ _ => Nat.zero_le _) m
  rw [Finsupp.notMem_support_iff.mp m]
  exact Nat.zero_le _

theorem branch_minus (i : I) : Rows.minus (branch c i).terms = top c := by
  change (((tags c i).map (term c)).map Term.negative).sum = _
  rw [sum_tags]
  have a : ∑ A ∈ (c i).support, (term c (i,some A)).negative = minus c i := by
    refine sum_congr rfl fun A _ => ?_
    simp only [Term.negative,term,decide_eq_true_eq]
    split <;> omega
  rw [a]
  have := minus_top (c:=c) i
  simp only [Term.negative,term,Bool.false_eq_true,if_false]
  split <;> omega

theorem branch_plus (i : I) : Rows.plus (branch c i).terms = plus c i := by
  change (((tags c i).map (term c)).map Term.positive).sum = _
  rw [sum_tags]
  have a : ∑ A ∈ (c i).support, (term c (i,some A)).positive = plus c i := by
    refine sum_congr rfl fun A _ => ?_
    simp only [Term.positive,term,decide_eq_true_eq]
    split <;> omega
  rw [a]
  simp [Term.positive,term]

theorem branch_debit [DecidableEq V] [DecidableEq I] (i : I) : Rows.debit (branch c i).terms ≤ minus c i := by
  change (((tags c i).map (term c)).map Term.debit).sum ≤ _
  rw [sum_tags]
  have a : ∑ A ∈ (c i).support, (term c (i,some A)).debit ≤ minus c i := by
    refine sum_le_sum fun A _ => ?_
    simp only [Term.debit,Term.negative,term,decide_eq_true_eq]
    split
    · exact Nat.zero_le _
    split <;> omega
  simpa [Term.debit,term] using a

theorem cap_ge (i : I) : 2 * bits c * (tags c i).length + 1 ≤ cap c := by
  have := Nat.mul_le_mul_left (2 * bits c)
    (le_sup (f:=fun i => (tags c i).length) (mem_univ i))
  unfold cap
  omega

theorem branch_good [Fintype V] [DecidableEq V] [DecidableEq I] (i : I) :
    (branch c i).Good (sites univ) (bits c) (cap c) (top c) where
  term t ht := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact term_good p (by rwa [tags_row hp])
  shift := branch_minus i
  slope := by
    rw [branch_plus]
    exact (Nat.add_le_add_left (branch_debit i) _).trans_lt (below i)
  size := by
    have := cap_ge (c:=c) i
    simp only [branch,pads,List.length_map,List.length_range]
    omega

/-- The integer form on a profile of the base coordinates. -/
theorem branch_mark (i : I) (g : Finset (Node V I) → ℝ) (z : g ∅ = 0) :
    (branch c i).mark g = ∑ A ∈ (c i).support, (c i A : ℝ) * g (sites A) := by
  change (((tags c i).map (term c)).map fun t => t.value g).sum = _
  rw [sum_tags]
  simp only [Term.value,term,z,mul_zero,neg_zero,ite_self,add_zero,decide_eq_true_eq]
  refine sum_congr rfl fun A _ => ?_
  split
  · rw [Nat.cast_natAbs,abs_of_pos ‹_›]
  rw [Nat.cast_natAbs,abs_of_nonpos (not_lt.mp ‹_›)]
  push_cast; ring

end Compile
end EntGraph
#print axioms EntGraph.Compile.branch_good
#print axioms EntGraph.Compile.branch_mark
