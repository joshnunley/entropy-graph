import Load
import Binary
import Mathlib.Tactic.DeriveFintype

/-! Concrete coordinate names. A wire is named by a branch and either a set of
sites or none, the latter for the free adjustment of that branch. -/
noncomputable section
open Finset
namespace EntGraph

abbrev Tag (V I : Type) := I × Option (Finset V)

inductive Node (V I : Type)
  | site (v : V)
  | joint
  | token (p : Tag V I) (j : ℕ)
  | helper (p : Tag V I) (j : ℕ)
  | y (p : Tag V I) (j : ℕ)
  | z (p : Tag V I) (j : ℕ)
  | w (p : Tag V I) (j : ℕ)
  | wide (p : Tag V I) (j a : ℕ)
  | left (p : Tag V I) (j : ℕ)
  | right (p : Tag V I) (j : ℕ)
  | pad (i : I) (j : ℕ)
  | padHelper (i : I) (j : ℕ)
  | share (m : ℕ)
  deriving DecidableEq

namespace Node
variable {V I : Type}

/-- The wire of a coordinate, if any. -/
def tag : Node V I → Option (Tag V I)
  | token p _ | helper p _ | y p _ | z p _ | w p _ | wide p _ _ | left p _ | right p _ => some p
  | _ => none

/-- The branch of a coordinate, if any. -/
def row : Node V I → Option I
  | token p _ | helper p _ | y p _ | z p _ | w p _ | wide p _ _ | left p _ | right p _ => some p.1
  | pad i _ | padHelper i _ => some i
  | _ => none

def level : Node V I → ℕ
  | token _ j | helper _ j | y _ j | z _ j | w _ j | wide _ j _ | left _ j | right _ j => j
  | pad _ j | padHelper _ j => j
  | _ => 0

/-- Payload coordinates. -/
def Pay : Node V I → Prop
  | token _ _ | y _ _ | z _ _ | w _ _ | pad _ _ => True
  | _ => False

/-- Helper coordinates, except the joint helper. -/
def Help : Node V I → Prop
  | helper _ _ | wide _ _ _ | left _ _ | right _ _ | padHelper _ _ => True
  | _ => False

def wire (p : Tag V I) : Wire (Node V I) where
  token := token p
  helper := helper p
  step j := ⟨y p j,z p j,w p j,wide p j,left p j,right p j⟩

theorem row_tag {a : Node V I} {p : Tag V I} (h : a.tag = some p) : a.row = some p.1 := by
  cases a <;> simp_all [tag,row]

end Node

open Node
variable {V I : Type} [DecidableEq V] [DecidableEq I]

/-- Data and helpers of a wire carry its name and a level below n. -/
theorem word_names (p : Tag V I) (A B : Finset (Node V I)) (n c : ℕ) :
    (∀ a ∈ ((wire p).word A B n c).data, a.tag = some p ∧ a.level < n ∧ a.Pay) ∧
    (∀ a ∈ ((wire p).word A B n c).aux, a.tag = some p ∧ a.level < n ∧ a.Help) := by
  induction n generalizing c with
  | zero => simp [Wire.word,Piece.nil]
  | succ n ih =>
    have up {P : Node V I → Prop} {T : Finset (Node V I)}
        (h : ∀ a ∈ T, a.tag = some p ∧ a.level < n ∧ P a) :
        ∀ a ∈ T, a.tag = some p ∧ a.level < n+1 ∧ P a := fun a ha =>
      ⟨(h a ha).1,Nat.lt_succ_of_lt (h a ha).2.1,(h a ha).2.2⟩
    rw [Wire.word]
    generalize hq : (if 2^n ≤ c then ((wire p).word A B n (c-2^n)).join
      (Piece.token ((wire p).token n) ((wire p).helper n) A B) else (wire p).word A B n c) = q
    have old : (∀ a ∈ q.data, a.tag = some p ∧ a.level < n+1 ∧ a.Pay) ∧
        (∀ a ∈ q.aux, a.tag = some p ∧ a.level < n+1 ∧ a.Help) := by
      subst hq
      split
      · simp only [Piece.join,Piece.token,mem_union,or_imp,forall_and,mem_singleton]
        have d := up (ih (c-2^n)).1
        have e := up (ih (c-2^n)).2
        simp only [forall_and] at d e
        refine ⟨⟨⟨d.1,?_⟩,⟨d.2.1,?_⟩,d.2.2,?_⟩,⟨e.1,?_⟩,⟨e.2.1,?_⟩,e.2.2,?_⟩ <;>
          rintro _ rfl <;> simp [wire,tag,level,Pay,Help]
      exact ⟨up (ih c).1,up (ih c).2⟩
    constructor
    · intro a ha
      simp only [Piece.half,mem_union,mem_singleton] at ha
      rcases ha with ((ha | rfl) | rfl) | rfl
      · exact old.1 a ha
      all_goals simp [wire,tag,level,Pay]
    intro a ha
    simp only [Piece.half,mem_union,mem_singleton,mem_image] at ha
    rcases ha with ((ha | ⟨b,_,rfl⟩) | rfl) | rfl
    · exact old.2 a ha
    all_goals simp [wire,tag,level,Help]

/-- The loads of a wire. -/
def wordLoads (p : Tag V I) (A B : Finset (Node V I)) : ℕ → ℕ → List (Load (Node V I))
  | 0, _ => []
  | n+1, c =>
    if 2^n ≤ c then (wordLoads p A B n (c-2^n) ++ [⟨{token p n},A,B,{helper p n}⟩]) ++
      Loads.three (((wire p).word A B n (c-2^n)).data ∪ {token p n}) ((wire p).step n) (2*n)
    else wordLoads p A B n c ++
      Loads.three ((wire p).word A B n c).data ((wire p).step n) (2*n)

theorem word_loads (p : Tag V I) {A B X : Finset (Node V I)} (ha : A ⊆ X) (hb : B ⊆ X)
    (d : Disjoint A B) (n c : ℕ) :
    Loads ((wire p).word A B n c) X (wordLoads p A B n c) := by
  induction n generalizing c with
  | zero => exact Loads.nil
  | succ n ih =>
    have fresh (c : ℕ) (T : Finset (Node V I)) (h : ∀ a ∈ T, n ≤ a.level) :
        Disjoint ((wire p).word A B n c).aux T := by
      rw [disjoint_left]
      intro a h1 h2
      exact absurd ((word_names p A B n c).2 a h1).2.1 (not_lt.mpr (h a h2))
    have names : ∀ a ∈ (range (2*n+2)).image ((wire p).step n).wide ∪ {((wire p).step n).left} ∪
        {((wire p).step n).right}, n ≤ a.level := by
      intro a h
      simp only [mem_union,mem_singleton,mem_image] at h
      rcases h with (⟨b,_,rfl⟩ | rfl) | rfl <;> simp [wire,level]
    have a1 : Disjoint ((range (2*n+2)).image ((wire p).step n).wide)
        {((wire p).step n).left} := by simp [wire]
    have a2 : Disjoint ((range (2*n+2)).image ((wire p).step n).wide)
        {((wire p).step n).right} := by simp [wire]
    have a3 : ((wire p).step n).left ≠ ((wire p).step n).right := by simp [wire]
    rw [Wire.word,wordLoads]
    split
    · refine Loads.half ?_ _ _ ?_ a1 a2 a3
      · refine (ih _).join (Loads.token _ _ ha hb d) (fresh _ _ ?_)
        simp [Piece.token,wire,level]
      refine disjoint_union_left.mpr ⟨fresh _ _ names,?_⟩
      simp [Piece.token,wire]
    exact Loads.half (ih _) _ _ (fresh _ _ names) a1 a2 a3

end EntGraph
#print axioms EntGraph.word_names
#print axioms EntGraph.word_loads
