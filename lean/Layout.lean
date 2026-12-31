import Build
import Amounts

/-! Lengths of the payload coordinates for given ranks of the base. In every
branch they add up to the bound of that branch, and all capacities have room. -/
noncomputable section
open Finset
namespace EntGraph
open Node
variable {V I : Type} [DecidableEq V] [DecidableEq I]

/-- The length of a list of payloads and the rank of its base fit the capacity. -/
def Paid (g : Rank (Node V I)) (len : Node V I → ℝ) (l : Load (Node V I)) : Prop :=
  g.cond l.base l.side + ∑ a ∈ l.pay, len a ≤ l.help.card

namespace Compile
section rows
variable [Fintype V] [Fintype I] (c : I → Finset V →₀ ℤ) (g : Rank (Node V I))

/-- The worth of a unit of the wire p. -/
def gain (p : Tag V I) : ℝ := (term c p).worth g (sites univ)

/-- The fractional bound after the halving at level j. -/
def frac (p : Tag V I) (j : ℕ) : ℝ :=
  (((term c p).num % 2^(j+1) : ℕ):ℝ)/2^(j+1) * gain c g p

def len : Node V I → ℝ
  | .token p _ => gain c g p
  | .y p j | .z p j => 1 - frac c g p j
  | .w p j => frac c g p j
  | .pad _ _ => 1
  | _ => 0

variable {c g}

theorem gain_range (one : g (sites univ) ≤ 1) (p : Tag V I) : 0 ≤ gain c g p ∧ gain c g p ≤ 1 := by
  have h := ((g.cap ((term c p).input (sites univ)) (term c p).side).trans
    (g.mono (input_sites p))).trans one
  have k := g.cpos ((term c p).input (sites univ)) (term c p).side
  unfold gain Term.worth
  constructor <;> linarith

theorem frac_range (one : g (sites univ) ≤ 1) (p : Tag V I) (j : ℕ) :
    0 ≤ frac c g p j ∧ frac c g p j ≤ 1 := by
  obtain ⟨a,b⟩ := gain_range (c:=c) one p
  have r : (((term c p).num % 2^(j+1) : ℕ):ℝ)/2^(j+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (Nat.mod_lt _ (by positivity)).le
  exact ⟨mul_nonneg (by positivity) a,mul_le_one₀ r a b⟩

theorem len_range (one : g (sites univ) ≤ 1) (a : Node V I) : 0 ≤ len c g a ∧ len c g a ≤ 1 := by
  cases a with
  | token p j => exact gain_range one p
  | y p j | z p j => constructor <;> simp only [len] <;> linarith [frac_range (c:=c) one p j]
  | w p j => exact frac_range one p j
  | _ => simp [len]

theorem three_paid {p : Tag V I} {n : ℕ} {T : Finset (Node V I)}
    (low : ∀ a ∈ T, a ≠ .y p n ∧ a ≠ .z p n ∧ a ≠ .w p n)
    (sum : ∑ a ∈ T, len c g a = 2*n + 2*frac c g p n) :
    ∑ a ∈ T ∪ {.y p n} ∪ {.z p n} ∪ {.w p n}, len c g a = 2*(n+1:ℕ) + frac c g p n ∧
    ∀ l ∈ Loads.three T ((wire p).step n) (2*n), Paid g (len c g) l := by
  have y : Node.y p n ∉ T := fun h => (low _ h).1 rfl
  have z : Node.z p n ∉ T ∪ {.y p n} := by
    simp only [mem_union,mem_singleton,not_or]
    exact ⟨fun h => (low _ h).2.1 rfl,by simp⟩
  have w : Node.w p n ∉ T ∪ {.y p n} ∪ {.z p n} := by
    simp only [mem_union,mem_singleton,not_or]
    exact ⟨⟨fun h => (low _ h).2.2 rfl,by simp⟩,by simp⟩
  have two : ∑ a ∈ T ∪ {.y p n} ∪ {.z p n}, len c g a = 2*n + 2 := by
    rw [sum_union (disjoint_singleton_right.mpr z),sum_union (disjoint_singleton_right.mpr y),
      sum_singleton,sum_singleton,sum]
    simp only [len]
    ring
  constructor
  · rw [sum_union (disjoint_singleton_right.mpr w),two,sum_singleton]
    simp only [len]
    push_cast; ring
  have none : g.cond ∅ ∅ = 0 := by simp [Rank.cond]
  simp only [Loads.three,List.forall_mem_cons,Paid,none,zero_add]
  refine ⟨?_,?_,?_,by simp⟩
  · change ∑ a ∈ T ∪ {.y p n} ∪ {.z p n}, len c g a ≤ (((range (2*n+2)).image (Node.wide p n)).card : ℝ)
    rw [two,card_image_of_injective _ (fun a b h => (Node.wide.inj h).2.2),card_range]
    push_cast; exact le_rfl
  · change ∑ a ∈ {Node.y p n} ∪ {Node.w p n}, len c g a ≤ _
    rw [sum_union (by simp),sum_singleton,sum_singleton]
    simp [len]
  change ∑ a ∈ {Node.z p n} ∪ {Node.w p n}, len c g a ≤ _
  rw [sum_union (by simp),sum_singleton,sum_singleton]
  simp [len]

theorem word_paid (p : Tag V I) (n C : ℕ) (h : C = (term c p).num % 2^n) :
    ∑ a ∈ ((wire p).word ((term c p).input (sites univ)) (term c p).side n C).data, len c g a =
      2*n + (C:ℝ)/2^n * gain c g p ∧
    ∀ l ∈ wordLoads p ((term c p).input (sites univ)) (term c p).side n C, Paid g (len c g) l := by
  induction n generalizing C with
  | zero => simp [Wire.word,Piece.nil,wordLoads,h,Nat.mod_one]
  | succ n ih =>
    have small : C < 2^(n+1) := h ▸ Nat.mod_lt _ (by positivity)
    have old : C % 2^n = (term c p).num % 2^n := by
      rw [h,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 n.le_succ)]
    have fr : frac c g p n = (C:ℝ)/2^(n+1) * gain c g p := by rw [frac,← h]
    rw [pow_succ] at small
    have low (C : ℕ) : ∀ a ∈ ((wire p).word ((term c p).input (sites univ)) (term c p).side n C).data,
        a.level < n := fun a ha => ((word_names p _ _ n C).1 a ha).2.1
    rw [Wire.word,wordLoads]
    split
    · rename_i big
      have low' := low (C-2^n)
      obtain ⟨s,q⟩ := ih (C-2^n) (by
        rw [← old,Nat.mod_eq_sub_mod big,Nat.mod_eq_of_lt (by omega)])
      have t : Node.token p n ∉ ((wire p).word ((term c p).input (sites univ))
          (term c p).side n (C-2^n)).data := fun h => absurd (low' _ h) (lt_irrefl n)
      have res := three_paid (c:=c) (g:=g) (p:=p) (n:=n) (T:=((wire p).word ((term c p).input (sites univ))
          (term c p).side n (C-2^n)).data ∪ {.token p n}) (by
        intro a ha
        rcases mem_union.mp ha with ha | ha
        · refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> exact absurd (low' _ ha) (lt_irrefl n)
        rw [mem_singleton.mp ha]
        simp) (by
        rw [sum_union (disjoint_singleton_right.mpr t),s,sum_singleton,fr,Nat.cast_sub big]
        simp only [len]
        push_cast; rw [pow_succ]; field_simp; ring)
      refine ⟨res.1.trans (by rw [fr]),?_⟩
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact q l hl
        rw [List.mem_singleton.mp hl]
        simp [Paid,len,gain,Term.worth]
      exact res.2 l hl
    rename_i big
    have low' := low C
    obtain ⟨s,q⟩ := ih C (by rw [← old,Nat.mod_eq_of_lt (not_le.mp big)])
    have res := three_paid (c:=c) (g:=g) (p:=p) (n:=n) (T:=((wire p).word ((term c p).input (sites univ))
        (term c p).side n C).data) (by
      intro a ha
      refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> exact absurd (low' _ ha) (lt_irrefl n)) (by
      rw [s,fr,pow_succ]; field_simp)
    refine ⟨res.1.trans (by rw [fr]),?_⟩
    intro l hl
    exact (List.mem_append.mp hl).elim (q l) (res.2 l)

theorem tag_paid (p : Tag V I) (h : p ∈ tags c p.1) :
    ∑ a ∈ ((term c p).part (sites univ) (bits c)).data, len c g a =
      2*bits c + ((term c p).num:ℝ)/2^bits c * gain c g p ∧
    ∀ l ∈ tagLoads c p, Paid g (len c g) l := by
  rw [part_eq]
  exact word_paid p _ _ (Nat.mod_eq_of_lt (term_good p h).2).symm

theorem parts_paid {ps : List (Tag V I)} (nd : ps.Nodup) (mem : ∀ p ∈ ps, p ∈ tags c p.1) :
    ∑ a ∈ (Rows.parts (sites univ) (bits c) (ps.map (term c))).data, len c g a =
      2*bits c*ps.length + (Rows.minus (ps.map (term c)) + Rows.mark (ps.map (term c)) g +
        Rows.plus (ps.map (term c)) * (1-g (sites univ)))/2^bits c ∧
    ∀ l ∈ ps.flatMap (tagLoads c), Paid g (len c g) l := by
  induction ps with
  | nil => simp [Rows.parts,Piece.nil,Rows.minus,Rows.mark,Rows.plus]
  | cons p ps ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨s,q⟩ := ih nd fun r hr => mem r (by simp [hr])
    obtain ⟨u,v⟩ := tag_paid (g:=g) p (mem p (by simp))
    have d : Disjoint ((term c p).part (sites univ) (bits c)).data
        (Rows.parts (sites univ) (bits c) (ps.map (term c))).data := by
      refine disjoint_left.mpr fun a h k => n ?_
      rw [part_eq] at h
      have x := ((word_names p _ _ _ _).1 a h).1
      obtain ⟨⟨q,hq,y⟩,_⟩ := (parts_names ps).1 a k
      rw [x] at y
      exact Option.some.inj y ▸ hq
    constructor
    · rw [List.map_cons,Rows.parts,Piece.join,sum_union d,u,s]
      have f := (term_good p (mem p (by simp))).1
      by_cases e : (term c p).pos = true <;>
        simp [Rows.minus,Rows.mark,Rows.plus,Term.negative,Term.value,Term.positive,gain,
          Term.worth,Term.input,Term.side,e,Rank.cond,g.zero,sdiff_union_of_subset f] <;> ring
    intro l hl
    rw [List.flatMap_cons,List.mem_append] at hl
    exact hl.elim (v l) (q l)

theorem pads_paid (i : I) {js : List ℕ} (nd : js.Nodup) :
    ∑ a ∈ (Rows.padding (js.map fun j => ((.pad i j,.padHelper i j) :
      Node V I × Node V I))).data, len c g a = js.length ∧
    ∀ l ∈ padLoads i js, Paid g (len c g) l := by
  constructor
  · induction js with
    | nil => simp [Rows.padding,Piece.nil]
    | cons j js ih =>
      obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
      have d : Disjoint ({.pad i j} : Finset (Node V I)) (Rows.padding (js.map fun j =>
          ((.pad i j,.padHelper i j) : Node V I × Node V I))).data := by
        refine disjoint_singleton_left.mpr fun k => n ?_
        obtain ⟨r,hr,e⟩ := (pad_names i js).1 _ k
        cases e
        exact hr
      rw [List.map_cons,Rows.padding,Piece.join,Piece.token,sum_union d,ih nd,sum_singleton]
      simp only [len,List.length_cons]
      push_cast; ring
  intro l hl
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  simp [Paid,len,Rank.cond]

/-- The lengths in a branch add up to its bound, and its capacities have room. -/
theorem row_paid (i : I) :
    ∑ a ∈ (rowPiece c i).data, len c g a = cap c + (top c + (branch c i).mark g +
      Rows.plus (branch c i).terms * (1-g (sites univ)))/2^bits c ∧
    ∀ l ∈ branchLoads c i, Paid g (len c g) l := by
  obtain ⟨s,q⟩ := parts_paid (g:=g) (tags_nodup (c:=c) i) fun p hp => by rwa [tags_row hp]
  obtain ⟨u,v⟩ := pads_paid (c:=c) (g:=g) i
    (js:=List.range (cap c - 2 * bits c * (tags c i).length)) List.nodup_range
  have d : Disjoint (Rows.parts (sites univ) (bits c) ((tags c i).map (term c))).data
      (Rows.padding (pads c i)).data := by
    refine disjoint_left.mpr fun a h k => ?_
    obtain ⟨j,_,rfl⟩ := (pad_names i _).1 a k
    obtain ⟨⟨p,_,e⟩,_⟩ := (parts_names _).1 _ h
    simp [tag] at e
  constructor
  · change ∑ a ∈ (Rows.parts (sites univ) (bits c) ((tags c i).map (term c))).data ∪
      (Rows.padding (pads c i)).data, len c g a = _
    rw [sum_union d,s,pads,u,List.length_range]
    have m := branch_minus (c:=c) i
    have k := cap_ge (c:=c) i
    rw [show Rows.minus ((tags c i).map (term c)) = top c from m,Nat.cast_sub (by omega)]
    simp only [Branch.mark,branch]
    push_cast; ring
  intro l hl
  exact (List.mem_append.mp hl).elim (q l) (v l)

end rows

variable [Fintype V] {m : ℕ} {c : Fin (m+1) → Finset V →₀ ℤ} {g : Rank (Node V (Fin (m+1)))}

theorem all_paid (one : g (sites univ) ≤ 1) : ∀ l ∈ loads c, Paid g (len c g) l := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · simpa [Paid,Rank.cond,g.zero] using one
  obtain ⟨i,_,hl⟩ := List.mem_flatMap.mp hl
  exact (row_paid i).2 l hl

end Compile
end EntGraph
#print axioms EntGraph.Compile.row_paid
#print axioms EntGraph.Compile.all_paid
