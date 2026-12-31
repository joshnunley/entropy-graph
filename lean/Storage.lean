import Shannon
import Request
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Storage codes. A finite set of states S and a value c a s of every
coordinate a in every state. The code obeys a set of requests when the
known coordinates determine the target. Its size is the number of
different words on the ground set M. -/
noncomputable section
open Finset
namespace EntGraph
variable {α S A : Type}

def Obeys (J : Jobs α) (c : α → S → A) : Prop :=
  ∀ q ∈ J, ∀ s x, Agree c q.2 s x → c q.1 s = c q.1 x

def word (M : Finset α) (c : α → S → A) (s : S) : M → A := fun a => c a s

theorem word_eq {M : Finset α} {c : α → S → A} {s x : S} :
    word M c s = word M c x ↔ Agree c M s x :=
  ⟨fun e a h => congrFun e ⟨a,h⟩,fun e => funext fun a => e a a.2⟩

variable [Fintype S]

open scoped Classical in
def words (M : Finset α) (c : α → S → A) : Finset (M → A) := univ.image (word M c)

theorem words_pos [Nonempty S] (M : Finset α) (c : α → S → A) : 0 < (words M c).card := by
  classical
  exact card_pos.mpr (univ_nonempty.image _)

/-- If every word is shared by at most n states, there are at least |S|/n words. -/
theorem words_ge {M : Finset α} {c : α → S → A} {n : ℕ} (h : ∀ s, (atom c M s).card ≤ n) :
    Fintype.card S ≤ n * (words M c).card := by
  classical
  refine card_le_mul_card_image (s:=univ) (f:=word M c) n fun w hw => ?_
  obtain ⟨s,_,rfl⟩ := mem_image.mp hw
  refine (card_le_card fun x hx => ?_).trans (h s)
  exact mem_atom.mpr (word_eq.mp (mem_filter.mp hx).2.symm)

theorem words_le {M : Finset α} [Fintype A] (c : α → S → A) :
    (words M c).card ≤ Fintype.card A ^ M.card := by
  classical
  refine (card_le_univ _).trans ?_
  simp

theorem words_inj {M : Finset α} {c : α → S → A} (h : Function.Injective (word M c)) :
    (words M c).card = Fintype.card S := by
  classical
  exact (card_image_of_injective _ h).trans card_univ

section uniform
variable [Nonempty S]
def flat (S : Type) [Fintype S] : S → ℝ := fun _ => 1 / Fintype.card S

theorem states_pos : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos

theorem flat_law : Law (flat S) where
  nn _ := by unfold flat; positivity
  one := by simp [flat]

omit [Nonempty S] in
theorem flat_mass (c : α → S → A) (B : Finset α) (s : S) :
    mass (flat S) c B s = (atom c B s).card / Fintype.card S := by
  simp [mass,flat,div_eq_mul_inv]

/-- Entropy of the uniform law when all classes on B have n states. -/
theorem flat_ent {c : α → S → A} {B : Finset α} {n : ℕ} (h : ∀ s, (atom c B s).card = n) :
    ent (flat S) c B = Real.log (Fintype.card S) - Real.log n := by
  have k := states_pos (S:=S)
  obtain ⟨z⟩ := ‹Nonempty S›
  have m : (0:ℝ) < n := by
    rw [← h z]; exact_mod_cast card_pos.mpr ⟨z,mem_atom.mpr Agree.rfl'⟩
  unfold ent
  simp_rw [flat_mass,h,Real.log_div m.ne' k.ne']
  rw [← sum_mul,flat_law.one]
  ring

/-- The uniform law has at least as much entropy as the logarithm of |S|/n. -/
theorem flat_ge {c : α → S → A} {B : Finset α} {n : ℕ} (h : ∀ s, (atom c B s).card ≤ n) :
    Real.log (Fintype.card S) - Real.log n ≤ ent (flat S) c B := by
  have k := states_pos (S:=S)
  have each : ∀ s ∈ (univ : Finset S), flat S s * Real.log (mass (flat S) c B s) ≤
      flat S s * (Real.log n - Real.log (Fintype.card S)) := by
    intro s _
    refine mul_le_mul_of_nonneg_left ?_ (flat_law.nn s)
    have m : (0:ℝ) < (atom c B s).card := by
      exact_mod_cast card_pos.mpr ⟨s,mem_atom.mpr Agree.rfl'⟩
    rw [flat_mass,Real.log_div m.ne' k.ne']
    exact sub_le_sub_right (Real.log_le_log m (by exact_mod_cast h s)) _
  have t := sum_le_sum each
  rw [← sum_mul,flat_law.one] at t
  unfold ent
  linarith

variable [DecidableEq α] [Fintype A] [Nonempty A]

/-- Joint entropies of a storage code divided by w, the logarithm of the alphabet or more. -/
def codeRank (c : α → S → A) {w : ℝ} (pos : 0 < w) (big : Real.log (Fintype.card A) ≤ w) :
    Rank α :=
  (flat_law (S:=S)).rank (c:=c) pos fun a =>
    (flat_law.ent_card (c a) fun _ _ e => Agree.single.mpr e).trans big

theorem codeRank_val (c : α → S → A) {w : ℝ} (pos : 0 < w)
    (big : Real.log (Fintype.card A) ≤ w) (B : Finset α) :
    codeRank c pos big B = ent (flat S) c B / w := rfl

theorem codeRank_valid {c : α → S → A} {w : ℝ} (pos : 0 < w)
    (big : Real.log (Fintype.card A) ≤ w) {J : Jobs α} (o : Obeys J c) :
    Valid (codeRank c pos big) J := by
  intro q hq
  have e : ent (flat S) c ({q.1} ∪ q.2) = ent (flat S) c q.2 := by
    unfold ent mass
    have (s : S) : atom c ({q.1} ∪ q.2) s = atom c q.2 s := by
      ext x
      rw [mem_atom,mem_atom,Agree.union,Agree.single]
      exact ⟨fun h => h.2,fun h => ⟨o q hq s x h,h⟩⟩
    simp_rw [this]
  unfold Rank.Gets Rank.cond
  rw [codeRank_val,codeRank_val,e,sub_self]

end uniform
end EntGraph
#print axioms EntGraph.words_ge
#print axioms EntGraph.flat_ent
#print axioms EntGraph.codeRank_valid
