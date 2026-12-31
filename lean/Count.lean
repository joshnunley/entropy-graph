import Receivers

/-! The exact number of coordinates and requests of the compiled program. -/
noncomputable section
open Finset
namespace EntGraph
open Node

section general
variable {α : Type} [DecidableEq α]

theorem ask_card {A B : Finset α} (d : Disjoint A B) : (ask A B).card = A.card := by
  rw [ask,sdiff_eq_self_of_disjoint d]
  exact card_image_of_injective _ fun x y h => (Prod.mk.inj h).1

theorem mem_ask {A B : Finset α} {q : α × Finset α} : q ∈ ask A B ↔ q.1 ∈ A \ B ∧ q.2 = B := by
  rw [ask,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,rfl⟩
  rintro ⟨h,e⟩
  exact ⟨q.1,h,by rw [← e]⟩

theorem load_card {l : Load α} (a : Disjoint l.pay l.base) (b : Disjoint l.pay l.side)
    (c : Disjoint l.base l.side) (h : Disjoint l.help (l.pay ∪ l.base ∪ l.side)) :
    l.jobs.card = l.help.card + (l.pay.card + l.base.card) := by
  have d : Disjoint (l.pay ∪ l.base) (l.help ∪ l.side) := by
    refine disjoint_union_right.mpr ⟨?_,disjoint_union_left.mpr ⟨b,c⟩⟩
    exact (h.mono_right subset_union_left).symm
  rw [Load.jobs,capacity,card_union_of_disjoint,ask_card h,ask_card d,card_union_of_disjoint a]
  refine disjoint_left.mpr fun q h1 h2 => ?_
  rw [mem_ask] at h1 h2
  exact disjoint_left.mp h (mem_sdiff.mp h1.1).1
    (mem_union_left _ (mem_sdiff.mp h2.1).1)

/-- Requests of loads with different fresh helpers are different. -/
theorem jobs_apart {l r : Load α} (ne : l.help.Nonempty) (h : Disjoint l.help r.help)
    (a : Disjoint l.help (r.pay ∪ r.base ∪ r.side))
    (b : Disjoint r.help (l.pay ∪ l.base ∪ l.side)) :
    Disjoint l.jobs r.jobs := by
  refine disjoint_left.mpr fun q h1 h2 => ?_
  rw [Load.jobs,capacity,mem_union,mem_ask,mem_ask] at h1 h2
  rcases h1 with ⟨h1,e1⟩ | ⟨h1,e1⟩ <;> rcases h2 with ⟨h2,e2⟩ | ⟨h2,e2⟩
  · exact disjoint_left.mp h (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1
  · exact disjoint_left.mp a (mem_sdiff.mp h1).1 (mem_union_left _ (mem_sdiff.mp h2).1)
  · exact disjoint_left.mp b (mem_sdiff.mp h2).1 (mem_union_left _ (mem_sdiff.mp h1).1)
  obtain ⟨x,hx⟩ := ne
  have : x ∈ r.help ∪ r.side := by
    rw [← e2,e1]
    exact mem_union_left _ hx
  rcases mem_union.mp this with k | k
  · exact disjoint_left.mp h hx k
  exact disjoint_left.mp a hx (mem_union_right _ k)

theorem list_card {β γ : Type} [DecidableEq β] (f : γ → Finset β) {ls : List γ} {T : Finset β}
    (mem : ∀ b, b ∈ T ↔ ∃ l ∈ ls, b ∈ f l) (ap : ls.Pairwise fun l r => Disjoint (f l) (f r)) :
    T.card = (ls.map fun l => (f l).card).sum := by
  induction ls generalizing T with
  | nil =>
    rw [show T = ∅ from eq_empty_of_forall_notMem fun b h => by simpa using (mem b).mp h]
    rfl
  | cons l ls ih =>
    obtain ⟨p,ap⟩ := List.pairwise_cons.mp ap
    have e : T = f l ∪ T.filter fun b => ∃ r ∈ ls, b ∈ f r := by
      ext b
      rw [mem_union,mem_filter,mem,List.exists_mem_cons_iff]
      tauto
    have k := ih (T:=T.filter fun b => ∃ r ∈ ls, b ∈ f r) (fun b => by
      rw [mem_filter,mem,List.exists_mem_cons_iff]
      tauto) ap
    rw [e,card_union_of_disjoint,k,List.map_cons,List.sum_cons]
    refine disjoint_left.mpr fun b h1 h2 => ?_
    obtain ⟨r,hr,h⟩ := (mem_filter.mp h2).2
    exact disjoint_left.mp (p r hr) h1 h

/-- A chain of requests between disjoint payload lists. -/
theorem path_card {A B : Finset α} {ps : List (Piece α)} (ab : Disjoint B A)
    (pa : ∀ p ∈ ps, Disjoint p.data A) (pb : ∀ p ∈ ps, Disjoint p.data B)
    (ap : ps.Pairwise fun p q => Disjoint p.data q.data) :
    (path A B ps).card = (ps.map fun p => p.data.card).sum + B.card ∧
      ∀ q ∈ path A B ps, q.1 ∈ B ∨ ∃ p ∈ ps, q.1 ∈ p.data := by
  induction ps generalizing A with
  | nil =>
    refine ⟨by simp [path,ask_card ab],fun q hq => .inl ?_⟩
    exact (mem_sdiff.mp (mem_ask.mp hq).1).1
  | cons p ps ih =>
    obtain ⟨a,ap⟩ := List.pairwise_cons.mp ap
    obtain ⟨u,v⟩ := ih (pb p (by simp)).symm (fun r hr => (a r hr).symm)
      (fun r hr => pb r (by simp [hr])) ap
    constructor
    · rw [path,card_union_of_disjoint,ask_card (pa p (by simp)),u,List.map_cons,List.sum_cons,
        add_assoc]
      refine disjoint_left.mpr fun q h1 h2 => ?_
      have k := (mem_sdiff.mp (mem_ask.mp h1).1).1
      rcases v q h2 with h | ⟨r,hr,h⟩
      · exact disjoint_left.mp (pb p (by simp)) k h
      exact disjoint_left.mp (a r hr) k h
    intro q hq
    rcases mem_union.mp hq with h | h
    · exact .inr ⟨p,by simp,(mem_sdiff.mp (mem_ask.mp h).1).1⟩
    exact (v q h).imp id fun ⟨r,hr,k⟩ => ⟨r,by simp [hr],k⟩

end general

/-- Payloads, helpers and capacity requests of a weighted list with numerator c read in n
bits, when a unit has a base coordinates in its data. -/
def wordData : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, c => (if 2^n ≤ c then wordData n (c-2^n) + 1 else wordData n c) + 3

def wordHelp : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, c => (if 2^n ≤ c then wordHelp n (c-2^n) + 1 else wordHelp n c) + (2*n+4)

def wordAsk (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, c => (if 2^n ≤ c then wordAsk a n (c-2^n) + (1+a) + (wordData n (c-2^n) + 1)
      else wordAsk a n c + wordData n c) + 6

section word
variable {V I : Type} [DecidableEq V] [DecidableEq I] (p : Tag V I) (A B : Finset (Node V I))

theorem word_data (n c : ℕ) : ((wire p).word A B n c).data.card = wordData n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have old (c : ℕ) {a : Node V I} (h : n ≤ a.level) : a ∉ ((wire p).word A B n c).data :=
      fun k => absurd ((word_names p A B n c).1 a k).2.1 (not_lt.mpr h)
    rw [Wire.word,wordData]
    simp only [Piece.half]
    split
    · simp only [Piece.join,Piece.token,wire]
      rw [card_union_of_disjoint,card_union_of_disjoint,card_union_of_disjoint,
        card_union_of_disjoint]
      · change ((wire p).word A B n (c-2^n)).data.card + _ + _ + _ + _ = _
        rw [ih]
        simp
      all_goals simp [disjoint_singleton_right]
      all_goals exact old _ (by simp [level])
    simp only [wire]
    rw [card_union_of_disjoint,card_union_of_disjoint,card_union_of_disjoint]
    · change ((wire p).word A B n c).data.card + _ + _ + _ = _
      rw [ih]
      simp
    all_goals simp [disjoint_singleton_right]
    all_goals exact old _ (by simp [level])

theorem word_help (n c : ℕ) :
    ((wordLoads p A B n c).map fun l => l.help.card).sum = wordHelp n c := by
  have w (n : ℕ) : ((range (2*n+2)).image ((wire p).step n).wide).card = 2*n+2 := by
    rw [card_image_of_injective,card_range]
    intro a b h
    simpa [wire] using h
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [wordLoads,wordHelp]
    split <;>
    · simp only [Loads.three,List.map_append,List.sum_append,ih,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,w,card_singleton]
      omega

theorem word_ask (n c : ℕ) :
    ((wordLoads p A B n c).map fun l => l.pay.card + l.base.card).sum = wordAsk A.card n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have old (c : ℕ) {a : Node V I} (h : n ≤ a.level) : a ∉ ((wire p).word A B n c).data :=
      fun k => absurd ((word_names p A B n c).1 a k).2.1 (not_lt.mpr h)
    have two {a b : Node V I} (h : a ≠ b) : ({a} ∪ {b} : Finset (Node V I)).card = 2 := by
      rw [card_union_of_disjoint (by simpa using h)]
      rfl
    have yz (T : Finset (Node V I)) (h1 : .y p n ∉ T) (h2 : .z p n ∉ T) :
        (T ∪ {((wire p).step n).y} ∪ {((wire p).step n).z}).card = T.card + 2 := by
      rw [card_union_of_disjoint,card_union_of_disjoint]
      · simp
      · simpa [wire] using h1
      simpa [wire] using h2
    have yw : ({((wire p).step n).y} ∪ {((wire p).step n).w} : Finset (Node V I)).card = 2 :=
      two (by simp [wire])
    have zw : ({((wire p).step n).z} ∪ {((wire p).step n).w} : Finset (Node V I)).card = 2 :=
      two (by simp [wire])
    rw [wordLoads,wordAsk]
    split
    · simp only [Loads.three,List.map_append,List.sum_append,ih,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,card_singleton,card_empty,yw,zw]
      rw [yz _ (by simpa using old _ (by simp [level])) (by simpa using old _ (by simp [level])),
        card_union_of_disjoint (by simpa using old _ (by simp [level])),word_data,card_singleton]
      omega
    simp only [Loads.three,List.map_append,List.sum_append,ih,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,card_empty,yw,zw]
    rw [yz _ (old _ (by simp [level])) (old _ (by simp [level])),word_data]
    omega

end word
end EntGraph
#print axioms EntGraph.path_card
#print axioms EntGraph.word_data
#print axioms EntGraph.word_ask
