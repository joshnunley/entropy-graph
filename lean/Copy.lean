import Profiles
import ValueCode

/-! Two conditionally independent copies of a finite random variable, and the
Zhang-Yeung inequality. -/
noncomputable section
open Finset
namespace EntGraph

section maps
variable {V S T A : Type} [Fintype S] [Fintype T] {p : S → ℝ} {r : T → ℝ}

open scoped Classical in
/-- Entropies of functions of g depend only on the law of g. -/
theorem ent_map (x : V → S → A) (g : T → S) (h : ∀ s, ∑ w with g w = s, r w = p s)
    (B : Finset V) : ent r (fun v w => x v (g w)) B = ent p x B := by
  have k (w : T) : mass r (fun v w => x v (g w)) B w = mass p x B (g w) := by
    unfold mass
    rw [← sum_fiberwise_of_maps_to (s:=atom (fun v w => x v (g w)) B w) (t:=atom x B (g w))
      (g:=g) fun y hy => mem_atom.mpr fun b hb => mem_atom.mp hy b hb]
    refine sum_congr rfl fun s hs => ?_
    rw [← h s]
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    rw [mem_filter,mem_filter,mem_atom]
    refine ⟨fun a => ⟨mem_univ _,a.2⟩,fun a => ⟨fun b hb => ?_,a.2⟩⟩
    beta_reduce
    rw [a.2]
    exact mem_atom.mp hs b hb
  unfold ent
  rw [← sum_fiberwise univ g]
  refine congrArg Neg.neg (sum_congr rfl fun s _ => ?_)
  rw [← h s,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [k,(mem_filter.mp hw).2]

open scoped Classical in
theorem mass_ite {A : Type} (x : V → S → A) (B : Finset V) (s : S) :
    mass p x B s = ∑ y, if Agree x B s y then p y else 0 := by
  rw [mass,atom,sum_filter]

/-- Entropy depends only on the classes inside the support. -/
theorem ent_support {W B : Type} {y : V → T → A} {z : W → T → B} {C : Finset V} {D : Finset W}
    (h : ∀ w u, r w ≠ 0 → r u ≠ 0 → (Agree y C w u ↔ Agree z D w u)) :
    ent r y C = ent r z D := by
  classical
  refine congrArg Neg.neg (sum_congr rfl fun w _ => ?_)
  by_cases e : r w = 0
  · rw [e,zero_mul,zero_mul]
  congr 2
  rw [mass_ite,mass_ite]
  refine sum_congr rfl fun u _ => ?_
  by_cases k : r u = 0
  · rw [k,ite_self,ite_self]
  simp only [h w u e k]

end maps

section copy
variable {V S A : Type} [DecidableEq V] [Fintype S]

open scoped Classical in
/-- Two copies of the state that share the variables in U and are otherwise independent. -/
def glue (p : S → ℝ) (x : V → S → A) (U : Finset V) (w : S × S) : ℝ :=
  if Agree x U w.1 w.2 then p w.1 * p w.2 / mass p x U w.1 else 0

/-- All variables of the first copy, and variable c of the second. -/
def twin (x : V → S → A) (c : V) : Option V → S × S → A
  | some v, w => x v w.1
  | none, w => x c w.2

variable {p : S → ℝ} (l : Law p) {x : V → S → A} {U W B : Finset V} {c : V}
include l

omit [DecidableEq V] in
theorem glue_left (s : S) : ∑ t, glue p x U (s,t) = p s := by
  classical
  have e (t : S) : glue p x U (s,t) = p s / mass p x U s * if Agree x U s t then p t else 0 := by
    unfold glue
    split
    · ring
    rw [mul_zero]
  simp only [e]
  rw [← mul_sum,← mass_ite]
  by_cases z : mass p x U s = 0
  · have := l.mass_ge (c:=x) (B:=U) (s:=s)
    rw [z] at this ⊢
    rw [mul_zero]
    exact le_antisymm (l.nn s) this
  exact div_mul_cancel₀ _ z

omit [DecidableEq V] l in
theorem glue_symm (s t : S) : glue p x U (s,t) = glue p x U (t,s) := by
  unfold glue
  by_cases h : Agree x U s t
  · rw [if_pos h,if_pos h.symm,mass_eq h,mul_comm (p s)]
  rw [if_neg h,if_neg fun k => h k.symm]

omit [DecidableEq V] in
theorem glue_right (t : S) : ∑ s, glue p x U (s,t) = p t := by
  simp only [glue_symm _ t]
  exact glue_left l t

omit [DecidableEq V] in
theorem glue_law : Law (glue p x U) where
  nn w := by
    unfold glue
    split
    · exact div_nonneg (mul_nonneg (l.nn _) (l.nn _)) l.mass_nn
    exact le_rfl
  one := by
    rw [Fintype.sum_prod_type]
    simp only [glue_left l]
    exact l.one

omit [DecidableEq V] in
theorem sum_left (f : S → ℝ) : ∑ w, glue p x U w * f w.1 = ∑ s, p s * f s := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  change ∑ t, glue p x U (s,t) * f s = _
  rw [← sum_mul,glue_left l]

omit [DecidableEq V] in
theorem sum_right (f : S → ℝ) : ∑ w, glue p x U w * f w.2 = ∑ s, p s * f s := by
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun s _ => ?_
  change ∑ t, glue p x U (t,s) * f s = _
  rw [← sum_mul,glue_right l]

omit [DecidableEq V] l in
theorem glue_agree {w : S × S} (h : glue p x U w ≠ 0) : Agree x U w.1 w.2 := by
  unfold glue at h
  by_contra k
  exact h (if_neg k)

omit [DecidableEq V] in
theorem twin_left (c : V) (B : Finset V) :
    ent (glue p x U) (twin x c) (B.map .some) = ent p x B := by
  classical
  have h : ∀ s, ∑ w : S × S with w.1 = s, glue p x U w = p s := by
    intro s
    rw [sum_filter,Fintype.sum_prod_type,sum_eq_single s]
    · simp only [if_true]
      exact glue_left l s
    · intro t _ e
      exact sum_eq_zero fun u _ => if_neg e
    · simp
  rw [← ent_map x Prod.fst h B]
  refine ent_congr _ fun s y => ?_
  simp [Agree,twin]

theorem twin_mixed (h : B ⊆ U) :
    ent (glue p x U) (twin x c) (insert none (B.map .some)) = ent p x (insert c B) := by
  classical
  have k : ∀ s, ∑ w : S × S with w.2 = s, glue p x U w = p s := by
    intro s
    rw [sum_filter,Fintype.sum_prod_type_right,sum_eq_single s]
    · simp only [if_true]
      exact glue_right l s
    · intro t _ e
      exact sum_eq_zero fun u _ => if_neg e
    · simp
  rw [← ent_map x Prod.snd k]
  refine ent_support fun w u hw hu => ?_
  have a := (glue_agree hw).sub h
  have b := (glue_agree hu).sub h
  simp only [Agree,mem_insert,forall_eq_or_imp,mem_map,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂,twin,Function.Embedding.some_apply]
  refine and_congr_right fun _ => forall_congr' fun v => forall_congr' fun hv => ?_
  rw [a v hv,b v hv]

theorem twin_all (h : U ⊆ W) :
    ent (glue p x U) (twin x c) (insert none (W.map .some)) =
      ent p x W + ent p x (insert c U) - ent p x U := by
  classical
  have key (w : S × S) (hw : glue p x U w ≠ 0) :
      mass (glue p x U) (twin x c) (insert none (W.map .some)) w =
        mass p x W w.1 * mass p x (insert c U) w.2 / mass p x U w.1 := by
    have a := glue_agree hw
    have ag (u : S × S) : Agree (twin x c) (insert none (W.map .some)) w u ↔
        x c w.2 = x c u.2 ∧ Agree x W w.1 u.1 := by
      simp [Agree,twin]
    rw [mass_ite,mass_ite (B:=W),mass_ite (B:=insert c U),sum_mul_sum,sum_div,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun t _ => ?_
    simp only [ag]
    by_cases k : Agree x W w.1 s
    · have b := k.sub h
      have e : Agree x U s t ↔ Agree x U w.2 t :=
        ⟨fun q => a.symm.trans (b.trans q),fun q => b.symm.trans (a.trans q)⟩
      have f : Agree x (insert c U) w.2 t ↔ x c w.2 = x c t ∧ Agree x U w.2 t := by
        simp [Agree]
      simp only [k,and_true,if_true,f,glue,e,mass_eq b]
      by_cases i : x c w.2 = x c t <;> by_cases j : Agree x U w.2 t <;> simp [i,j]
    simp [k]
  have each (w : S × S) : glue p x U w * Real.log (mass (glue p x U) (twin x c)
      (insert none (W.map .some)) w) = glue p x U w * Real.log (mass p x W w.1) +
        glue p x U w * Real.log (mass p x (insert c U) w.2) -
          glue p x U w * Real.log (mass p x U w.1) := by
    by_cases hw : glue p x U w = 0
    · simp [hw]
    have ne : p w.1 ≠ 0 ∧ p w.2 ≠ 0 := by
      unfold glue at hw
      constructor <;> intro z <;> simp [z] at hw
    have q1 : 0 < p w.1 := lt_of_le_of_ne (l.nn _) ne.1.symm
    have q2 : 0 < p w.2 := lt_of_le_of_ne (l.nn _) ne.2.symm
    have m1 : 0 < mass p x W w.1 := q1.trans_le l.mass_ge
    have m2 : 0 < mass p x (insert c U) w.2 := q2.trans_le l.mass_ge
    have m3 : 0 < mass p x U w.1 := q1.trans_le l.mass_ge
    rw [key w hw,Real.log_div (mul_pos m1 m2).ne' m3.ne',Real.log_mul m1.ne' m2.ne']
    ring
  rw [ent,sum_congr rfl fun w _ => each w,sum_sub_distrib,sum_add_distrib,
    sum_left l fun s => Real.log (mass p x W s),
    sum_right l fun s => Real.log (mass p x (insert c U) s),
    sum_left l fun s => Real.log (mass p x U s)]
  unfold ent
  ring

end copy

/-- The combination of Section 5, with A, B, C, D = 0, 1, 2, 3. -/
def psi (h : Table (Fin 4)) : ℝ :=
  2*h {0} + 2*h {1} - 3*h {0,1} + h {2} - 3*h {0,2} - 3*h {1,2} + 4*h {0,1,2} -
    h {0,3} - h {1,3} + h {0,1,3} + h {2,3}

/-- Psi is 2I(A;B) - I(C;D) - I(C;AB) - 3I(A;B|C) - I(A;B|D). -/
theorem psi_eq (h : Table (Fin 4)) (z : h ∅ = 0) :
    let I (X Y Z : Finset (Fin 4)) := h (X ∪ Z) + h (Y ∪ Z) - h Z - h (X ∪ Y ∪ Z)
    psi h = 2 * I {0} {1} ∅ - I {2} {3} ∅ - I {2} {0,1} ∅ - 3 * I {0} {1} {2} - I {0} {1} {3} := by
  have e1 : ({2} ∪ {0,1} ∪ ∅ : Finset (Fin 4)) = {0,1,2} := by decide
  have e2 : ({0} ∪ {1} ∪ {2} : Finset (Fin 4)) = {0,1,2} := by decide
  have e3 : ({0} ∪ {1} ∪ {3} : Finset (Fin 4)) = {0,1,3} := by decide
  have e4 : ({0} ∪ {1} ∪ ∅ : Finset (Fin 4)) = {0,1} := by decide
  have e5 : ({2} ∪ {3} ∪ ∅ : Finset (Fin 4)) = {2,3} := by decide
  have e6 : ({0} ∪ {2} : Finset (Fin 4)) = {0,2} := by decide
  have e7 : ({1} ∪ {2} : Finset (Fin 4)) = {1,2} := by decide
  have e8 : ({0} ∪ {3} : Finset (Fin 4)) = {0,3} := by decide
  have e9 : ({1} ∪ {3} : Finset (Fin 4)) = {1,3} := by decide
  simp only [e1,e2,e3,e4,e5,e6,e7,e8,e9,union_empty,z,psi]
  ring

/-- The Zhang-Yeung inequality for four finite random variables. -/
theorem zhang_yeung {S A : Type} [Fintype S] {p : S → ℝ} (l : Law p) (x : Fin 4 → S → A) :
    psi (ent p x) ≤ 0 := by
  have g := glue_law l (x:=x) (U:={0,1})
  let J := ent (glue p x {0,1}) (twin x 2)
  have sub (A B C D : Finset (Option (Fin 4))) (h : A ∪ B = C ∧ D ⊆ A ∧ D ⊆ B) :
      J C + J D ≤ J A + J B := by
    rw [← h.1]
    exact g.ent_sub h.2.1 h.2.2
  have old (B : Finset (Fin 4)) : J (B.map .some) = ent p x B := twin_left l 2 B
  have mix (B : Finset (Fin 4)) (h : B ⊆ {0,1}) :
      J (insert none (B.map .some)) = ent p x (insert 2 B) := twin_mixed l h
  have all (W : Finset (Fin 4)) (h : {0,1} ⊆ W) : J (insert none (W.map .some)) =
      ent p x W + ent p x (insert 2 {0,1}) - ent p x {0,1} := twin_all l h
  let N (B : Finset (Fin 4)) : Finset (Option (Fin 4)) := insert none (B.map .some)
  let M (B : Finset (Fin 4)) : Finset (Option (Fin 4)) := B.map .some
  have i1 := sub (N {0,2}) (N {1,2}) (N {0,1,2}) (N {2}) (by decide)
  have i2 := sub (N {0,3}) (N {1,3}) (N {0,1,3}) (N {3}) (by decide)
  have i3 := sub (M {0,2,3}) (N {2,3}) (N {0,2,3}) (M {2,3}) (by decide)
  have i4 := sub (M {0,1,2,3}) (N {0,2,3}) (N {0,1,2,3}) (M {0,2,3}) (by decide)
  have i5 := sub (N {2}) (N {3}) (N {2,3}) (N ∅) (by decide)
  have i6 := sub (M {0,2}) (N {0}) (N {0,2}) (M {0}) (by decide)
  have i7 := sub (M {1,2}) (N {1}) (N {1,2}) (M {1}) (by decide)
  have i8 := sub (M {0,3}) (N {0}) (N {0,3}) (M {0}) (by decide)
  have i9 := sub (M {1,3}) (N {1}) (N {1,3}) (M {1}) (by decide)
  have a1 := all {0,1,2} (by decide)
  have a2 := all {0,1,3} (by decide)
  have a3 := all {0,1,2,3} (by decide)
  have b1 := mix ∅ (by decide)
  have b2 := mix {0} (by decide)
  have b3 := mix {1} (by decide)
  have s1 : (insert 2 {0,1} : Finset (Fin 4)) = {0,1,2} := by decide
  have s2 : (insert 2 ∅ : Finset (Fin 4)) = {2} := by decide
  have s3 : (insert 2 {0} : Finset (Fin 4)) = {0,2} := by decide
  have s4 : (insert 2 {1} : Finset (Fin 4)) = {1,2} := by decide
  rw [s1] at a1 a2 a3
  rw [s2] at b1
  rw [s3] at b2
  rw [s4] at b3
  simp only [N,M,old] at i1 i2 i3 i4 i5 i6 i7 i8 i9
  unfold psi
  linarith

end EntGraph
#print axioms EntGraph.twin_all
#print axioms EntGraph.psi_eq
#print axioms EntGraph.zhang_yeung
