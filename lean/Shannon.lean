import Rank
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-! Joint entropies on a finite probability space, in natural units.
The coordinate a takes the value c a s at the outcome s. Only the
partition into outcomes with equal coordinates on B matters. -/
noncomputable section
open Finset
namespace EntGraph
variable {α S A : Type}

def Agree (c : α → S → A) (B : Finset α) (s x : S) : Prop := ∀ b ∈ B, c b s = c b x

namespace Agree
variable {c : α → S → A} {B C : Finset α} {s x y : S}
theorem rfl' : Agree c B s s := fun _ _ => rfl
theorem symm (a : Agree c B s x) : Agree c B x s := fun b h => (a b h).symm
theorem trans (a : Agree c B s x) (d : Agree c B x y) : Agree c B s y :=
  fun b h => (a b h).trans (d b h)
theorem sub (a : Agree c B s x) (h : C ⊆ B) : Agree c C s x := fun b w => a b (h w)
theorem union [DecidableEq α] : Agree c (B ∪ C) s x ↔ Agree c B s x ∧ Agree c C s x := by
  simp only [Agree,mem_union,or_imp,forall_and]
theorem single {a : α} : Agree c {a} s x ↔ c a s = c a x := by simp [Agree]
end Agree

variable [Fintype S]

open scoped Classical in
def atom (c : α → S → A) (B : Finset α) (s : S) : Finset S := univ.filter fun x => Agree c B s x

def mass (p : S → ℝ) (c : α → S → A) (B : Finset α) (s : S) := ∑ x ∈ atom c B s, p x

def ent (p : S → ℝ) (c : α → S → A) (B : Finset α) := -∑ s, p s * Real.log (mass p c B s)

structure Law (p : S → ℝ) : Prop where
  nn : ∀ s, 0 ≤ p s
  one : ∑ s, p s = 1

variable {p : S → ℝ} {c : α → S → A} {A' B C : Finset α} {s x y : S}

theorem mem_atom : x ∈ atom c B s ↔ Agree c B s x := by simp [atom]

theorem atom_eq (a : Agree c B s x) : atom c B s = atom c B x := by
  ext y
  rw [mem_atom,mem_atom]
  exact ⟨a.symm.trans,a.trans⟩

theorem mass_eq (a : Agree c B s x) : mass p c B s = mass p c B x := by
  unfold mass; rw [atom_eq a]

theorem atom_anti (h : C ⊆ B) : atom c B s ⊆ atom c C s :=
  fun _ w => mem_atom.mpr ((mem_atom.mp w).sub h)

namespace Law
variable (l : Law p)
include l

theorem mass_nn : 0 ≤ mass p c B s := sum_nonneg fun x _ => l.nn x

theorem mass_anti (h : C ⊆ B) : mass p c B s ≤ mass p c C s :=
  sum_le_sum_of_subset_of_nonneg (atom_anti h) fun x _ _ => l.nn x

theorem mass_ge : p s ≤ mass p c B s :=
  single_le_sum (f:=p) (fun x _ => l.nn x) (mem_atom.mpr Agree.rfl')

theorem mass_le : mass p c B s ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => l.nn x).trans_eq l.one

theorem inner [DecidableEq α] (x y : S) : open scoped Classical in
    ∑ s, (if Agree c B s x ∧ Agree c C s y then p s / mass p c (B ∪ C) s else 0) ≤ 1 := by
  classical
  by_cases e : ∃ z, Agree c B z x ∧ Agree c C z y
  · obtain ⟨z,zx,zy⟩ := e
    have each : ∀ s, (if Agree c B s x ∧ Agree c C s y then p s / mass p c (B ∪ C) s else 0) ≤
        (if s ∈ atom c (B ∪ C) z then p s else 0) / mass p c (B ∪ C) z := by
      intro s
      split
      · rename_i h
        have a : Agree c (B ∪ C) z s :=
          Agree.union.mpr ⟨zx.trans h.1.symm,zy.trans h.2.symm⟩
        rw [if_pos (mem_atom.mpr a),mass_eq a]
      · refine div_nonneg ?_ l.mass_nn
        split
        · exact l.nn s
        exact le_rfl
    refine (sum_le_sum fun s _ => each s).trans ?_
    rw [← sum_div,sum_ite_mem,univ_inter]
    exact div_self_le_one _
  rw [sum_eq_zero fun s _ => if_neg fun h => e ⟨s,h⟩]
  exact zero_le_one

theorem ratio [DecidableEq α] (hb : A' ⊆ B) (hc : A' ⊆ C) :
    ∑ s, p s * (mass p c B s * mass p c C s / (mass p c (B ∪ C) s * mass p c A' s)) ≤ 1 := by
  classical
  have expand (s : S) :
      p s * (mass p c B s * mass p c C s / (mass p c (B ∪ C) s * mass p c A' s)) =
      ∑ x, ∑ y, (p x * p y / mass p c A' x) *
        (if Agree c B s x ∧ Agree c C s y then p s / mass p c (B ∪ C) s else 0) := by
    have hx (x y : S) : (p x * p y / mass p c A' x) *
        (if Agree c B s x ∧ Agree c C s y then p s / mass p c (B ∪ C) s else 0) =
        (if x ∈ atom c B s then p x else 0) * ((if y ∈ atom c C s then p y else 0) *
          (p s / mass p c (B ∪ C) s / mass p c A' s)) := by
      by_cases u : Agree c B s x
      · by_cases v : Agree c C s y
        · rw [if_pos ⟨u,v⟩,if_pos (mem_atom.mpr u),if_pos (mem_atom.mpr v),mass_eq (u.sub hb)]
          ring
        rw [if_neg fun h => v h.2,if_neg fun h => v (mem_atom.mp h)]
        ring
      rw [if_neg fun h => u h.1,if_neg fun h => u (mem_atom.mp h)]
      ring
    simp_rw [hx,← mul_sum,← sum_mul]
    rw [sum_ite_mem,sum_ite_mem,univ_inter,univ_inter]
    change _ = mass p c B s * (mass p c C s * _)
    rw [mul_div_assoc,div_div]
    ring
  simp_rw [expand]
  rw [sum_comm]
  have step (x : S) : ∑ s, ∑ y, (p x * p y / mass p c A' x) *
      (if Agree c B s x ∧ Agree c C s y then p s / mass p c (B ∪ C) s else 0) ≤ p x := by
    rw [sum_comm]
    have one (y : S) : ∑ s, (p x * p y / mass p c A' x) *
        (if Agree c B s x ∧ Agree c C s y then p s / mass p c (B ∪ C) s else 0) ≤
        (if y ∈ atom c A' x then p y else 0) * (p x / mass p c A' x) := by
      rw [← mul_sum]
      by_cases w : y ∈ atom c A' x
      · rw [if_pos w]
        refine (mul_le_mul_of_nonneg_left (l.inner x y)
          (div_nonneg (mul_nonneg (l.nn x) (l.nn y)) l.mass_nn)).trans (le_of_eq ?_)
        ring
      rw [if_neg w,sum_eq_zero fun s _ => if_neg fun h => w (mem_atom.mpr
        ((h.1.sub hb).symm.trans (h.2.sub hc)))]
      simp
    refine (sum_le_sum fun y _ => one y).trans ?_
    rw [← sum_mul,sum_ite_mem,univ_inter]
    change mass p c A' x * _ ≤ _
    rcases (l.mass_nn (c:=c) (B:=A') (s:=x)).eq_or_lt with z | z
    · rw [← z]; simpa using l.nn x
    rw [mul_div_cancel₀ _ z.ne']
  exact (sum_le_sum fun x _ => step x).trans_eq l.one

theorem ent_zero : ent p c ∅ = 0 := by
  have a (s : S) : mass p c ∅ s = 1 := by
    rw [← l.one]
    unfold mass
    congr 1
    ext x
    simp [mem_atom,Agree]
  simp [ent,a]

theorem ent_mono (h : C ⊆ B) : ent p c C ≤ ent p c B := by
  refine neg_le_neg (sum_le_sum fun s _ => ?_)
  rcases (l.nn s).eq_or_lt with z | z
  · rw [← z]; simp
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (z.trans_le l.mass_ge) (l.mass_anti h)) z.le

theorem ent_sub [DecidableEq α] (hb : A' ⊆ B) (hc : A' ⊆ C) :
    ent p c (B ∪ C) + ent p c A' ≤ ent p c B + ent p c C := by
  have each (s : S) : p s - p s * (mass p c B s * mass p c C s /
      (mass p c (B ∪ C) s * mass p c A' s)) ≤
      p s * Real.log (mass p c (B ∪ C) s) + p s * Real.log (mass p c A' s) -
        p s * Real.log (mass p c B s) - p s * Real.log (mass p c C s) := by
    rcases (l.nn s).eq_or_lt with z | z
    · rw [← z]; simp
    have pos (D : Finset α) : 0 < mass p c D s := z.trans_le l.mass_ge
    have q := Real.add_one_le_exp (Real.log (mass p c B s * mass p c C s /
      (mass p c (B ∪ C) s * mass p c A' s)))
    rw [Real.exp_log (div_pos (mul_pos (pos _) (pos _)) (mul_pos (pos _) (pos _))),
      Real.log_div (mul_pos (pos _) (pos _)).ne' (mul_pos (pos _) (pos _)).ne',
      Real.log_mul (pos _).ne' (pos _).ne',Real.log_mul (pos _).ne' (pos _).ne'] at q
    have r := mul_le_mul_of_nonneg_left q z.le
    linarith
  have t := sum_le_sum fun s (_ : s ∈ univ) => each s
  simp only [sum_sub_distrib,sum_add_distrib] at t
  have u := l.ratio (c:=c) hb hc
  rw [l.one] at t
  unfold ent
  linarith

/-- The entropy of B is at most the logarithm of the number of its values. -/
theorem ent_card {T : Type} [Fintype T] [Nonempty T] (f : S → T)
    (hf : ∀ s x, f s = f x → Agree c B s x) : ent p c B ≤ Real.log (Fintype.card T) := by
  classical
  have k : (0:ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have each (s : S) : p s * -Real.log (mass p c B s) ≤
      p s * Real.log (Fintype.card T) + (p s / mass p c B s) / Fintype.card T - p s := by
    rcases (l.nn s).eq_or_lt with z | z
    · rw [← z]; simp
    have m : 0 < mass p c B s := z.trans_le l.mass_ge
    have q := Real.add_one_le_exp (Real.log (1 / (Fintype.card T * mass p c B s)))
    rw [Real.exp_log (by positivity),one_div,Real.log_inv,Real.log_mul k.ne' m.ne'] at q
    have r := mul_le_mul_of_nonneg_left q z.le
    have e : p s / mass p c B s / Fintype.card T = p s * (Fintype.card T * mass p c B s)⁻¹ := by
      field_simp
    rw [e]
    linarith
  have count : ∑ s, p s / mass p c B s ≤ Fintype.card T := by
    rw [← sum_fiberwise (s:=univ) (g:=f)]
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun t _ => ?_).trans (by simp)
    by_cases e : ∃ z, f z = t
    · obtain ⟨z,rfl⟩ := e
      have sub : univ.filter (fun s => f s = f z) ⊆ atom c B z := by
        intro s hs
        exact mem_atom.mpr (hf _ _ (mem_filter.mp hs).2.symm)
      have eq : ∀ s ∈ univ.filter (fun s => f s = f z), p s / mass p c B s =
          p s / mass p c B z := by
        intro s hs
        rw [mass_eq (hf s z (mem_filter.mp hs).2)]
      rw [sum_congr rfl eq,← sum_div]
      exact (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sub
        fun x _ _ => l.nn x) l.mass_nn).trans (div_self_le_one _)
    rw [filter_eq_empty_iff.mpr fun s _ h => e ⟨s,h⟩]
    simp
  have t := sum_le_sum fun s (_ : s ∈ univ) => each s
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_div,l.one,mul_neg,sum_neg_distrib] at t
  have u := (div_le_one k).mpr count
  unfold ent
  linarith

/-- Normalized entropies form a rank table once every coordinate costs at most one unit. -/
def rank [DecidableEq α] {w : ℝ} (pos : 0 < w) (u : ∀ a, ent p c {a} ≤ w) : Rank α where
  val B := ent p c B / w
  zero := by rw [l.ent_zero,zero_div]
  mono := fun _ _ h => div_le_div_of_nonneg_right (l.ent_mono h) pos.le
  sub B C := by
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (l.ent_sub inter_subset_left inter_subset_right) pos.le
  unit a := (div_le_one pos).mpr (u a)

end Law
end EntGraph
#print axioms EntGraph.Law.ent_sub
#print axioms EntGraph.Law.ent_card
#print axioms EntGraph.Law.rank
