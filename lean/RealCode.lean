import Install
import Place
import Binning
import LiftValue

/-! Unrestricted codes that reach the storage bound of a layout. The states are
the states of a base code together with one string of w bits. -/
noncomputable section
open Finset Module
namespace EntGraph
open Node

/-- Payloads keep their part of the string, base coordinates their value. -/
def strung {α S A B : Type} [DecidableEq α] {w : ℕ} {P : α → Finset (Fin w)} (X : Finset α)
    (b : α → S → A) (r : ∀ a, (P a → B) → A) (a : α) (z : S × (Fin w → B)) : A :=
  if a ∈ X then b a z.1 else r a fun x => z.2 x

section strung
variable {α S A B : Type} [DecidableEq α] {w : ℕ} {P : α → Finset (Fin w)} {X C : Finset α}
  {b : α → S → A} {r : ∀ a, (P a → B) → A} {s x : S × (Fin w → B)}

theorem strung_base (h : C ⊆ X) : Agree (strung X b r) C s x ↔ Agree b C s.1 x.1 := by
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  simp only [strung,if_pos (h ha)]

theorem strung_pay (h : Disjoint C X) (inj : ∀ a, Function.Injective (r a)) :
    Agree (strung X b r) C s x ↔ ∀ i ∈ C.biUnion P, s.2 i = x.2 i := by
  constructor
  · intro a i hi
    obtain ⟨v,hv,hi⟩ := mem_biUnion.mp hi
    have := a v hv
    simp only [strung,if_neg (disjoint_left.mp h hv)] at this
    exact congrFun (inj v this) ⟨i,hi⟩
  intro a v hv
  simp only [strung,if_neg (disjoint_left.mp h hv)]
  exact congrArg _ (funext fun i => a i (mem_biUnion.mpr ⟨v,hv,i.2⟩))

/-- Values of payloads and base coordinates, for one value of the side. -/
theorem strung_few [Fintype S] [Fintype B] {T C D : Finset α} (hT : Disjoint T X) (hC : C ⊆ X)
    (hD : D ⊆ X) (inj : ∀ a, Function.Injective (r a)) (s : S × (Fin w → B)) :
    fibre (strung X b r) D (T ∪ C) s ≤
      fibre b D C s.1 * Fintype.card B ^ (T.biUnion P).card := by
  classical
  let W := ((atom b D s.1).image (word C b)) ×ˢ (univ : Finset (T.biUnion P → B))
  have cW : W.card = fibre b D C s.1 * Fintype.card B ^ (T.biUnion P).card := by
    rw [card_product,card_univ,Fintype.card_fun,Fintype.card_coe]
    unfold fibre
    congr!
  rw [← cW]
  have _ : Nonempty ((C → A) × (T.biUnion P → B)) := ⟨word C b s.1,fun i => s.2 i⟩
  have eF : fibre (strung X b r) D (T ∪ C) s =
      ((atom (strung X b r) D s).image (word (T ∪ C) (strung X b r))).card := by
    unfold fibre
    congr!
  rw [eF]
  have ex : ∀ v ∈ (atom (strung X b r) D s).image (word (T ∪ C) (strung X b r)), ∃ u ∈ W,
      ∃ x, word (T ∪ C) (strung X b r) x = v ∧ word C b x.1 = u.1 ∧
        (fun i : T.biUnion P => x.2 i) = u.2 := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have := (strung_base hD).mp (mem_atom.mp hx)
    exact ⟨(word C b x.1,fun i => x.2 i),mem_product.mpr
      ⟨mem_image_of_mem _ (mem_atom.mpr this),mem_univ _⟩,x,rfl,rfl,rfl⟩
  choose! f h1 h2 using ex
  refine card_le_card_of_injOn f h1 fun u hu v hv k => ?_
  obtain ⟨x,rfl,x1,x2⟩ := h2 u hu
  obtain ⟨y,rfl,y1,y2⟩ := h2 v hv
  rw [← k] at y1 y2
  refine word_eq.mpr (Agree.union.mpr ⟨?_,?_⟩)
  · refine (strung_pay hT inj).mpr fun i hi => ?_
    exact congrFun (x2.trans y2.symm) ⟨i,hi⟩
  exact (strung_base hC).mpr (word_eq.mp (x1.trans y1.symm))

omit [DecidableEq α] in
/-- Codes that keep the base words and the string have many words. -/
theorem strung_words [Fintype S] [Nonempty S] [Fintype B] [Nonempty B] {N : Finset α} {f : α → S × (Fin w → B) → A}
    (base : ∀ s x, Agree f N s x → Agree b X s.1 x.1)
    (string : ∀ s x, Agree f N s x → s.2 = x.2) :
    (words X b).card * Fintype.card B ^ w ≤ (words N f).card := by
  classical
  let U := words X b ×ˢ (univ : Finset (Fin w → B))
  have cU : U.card = (words X b).card * Fintype.card B ^ w := by
    rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin]
  rw [← cU]
  have _ : Nonempty (N → A) := ⟨word N f (Classical.arbitrary _)⟩
  have ex : ∀ u ∈ U, ∃ v ∈ words N f, ∃ x : S × (Fin w → B),
      word N f x = v ∧ word X b x.1 = u.1 ∧ x.2 = u.2 := by
    intro u hu
    obtain ⟨s,_,hs⟩ := mem_image.mp (mem_product.mp hu).1
    exact ⟨_,mem_image_of_mem _ (mem_univ (s,u.2)),(s,u.2),rfl,hs,rfl⟩
  choose! g h1 h2 using ex
  refine card_le_card_of_injOn g h1 fun u hu v hv k => ?_
  obtain ⟨x,x1,x2,x3⟩ := h2 u hu
  obtain ⟨y,y1,y2,y3⟩ := h2 v hv
  have ag := word_eq.mp (x1.trans (k.trans y1.symm))
  refine Prod.ext ?_ ?_
  · rw [← x2,← y2]
    exact word_eq.mpr (base _ _ ag)
  rw [← x3,← y3]
  exact string _ _ ag
end strung

/-- A conditional count is the exponential of a conditional rank. -/
theorem even_room {α S A : Type} [DecidableEq α] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {b : α → S → A} {n : Finset α → ℕ} (e : Even b n) {W : ℝ} (pos : 0 < W)
    (big : Real.log (Fintype.card A) ≤ W) (C D : Finset α) (s : S) :
    W * (codeRank b pos big).cond C D = Real.log (fibre b D C s) := by
  have n1 : (0:ℝ) < n (C ∪ D) := by exact_mod_cast e.pos _
  have M0 : (0:ℝ) < fibre b D C s := by exact_mod_cast fibre_pos b D C s
  have v' : (fibre b D C s:ℝ) * n (C ∪ D) = n D := by exact_mod_cast e.fibre C D s
  rw [Rank.cond,codeRank_val,codeRank_val,flat_ent (e _),flat_ent (e _),← v',
    Real.log_mul M0.ne' n1.ne']
  field_simp
  ring

theorem room_pow {M u t h : ℕ} {x : ℝ} (pos : 0 < M) (e : t * Real.log 2 * x = Real.log M)
    (room : t * x + u ≤ t * h) : M * 2^u ≤ (2^t)^h := by
  have l2 := Real.log_pos one_lt_two
  have M0 : (0:ℝ) < M := by exact_mod_cast pos
  have goal : Real.log ((M:ℝ) * 2^u) ≤ Real.log ((2^t)^h) := by
    rw [Real.log_mul M0.ne' (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,← e]
    have := mul_le_mul_of_nonneg_right room l2.le
    linarith
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp goal

theorem card_bits (t : ℕ) : Fintype.card (Bits t) = 2^t := by simp [Bits]

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} {c : Fin (m+1) → Finset V →₀ ℤ}

theorem data_sites {C : Finset (Node V (Fin (m+1)))} (h : C ⊆ (program c).core.data) :
    Disjoint C (sites univ) :=
  disjoint_left.mpr fun a ha k => (site_kind k).1 ((core_names c).1 a (h ha)).2

/-- The old coordinates of the program: sites and payloads. -/
def ground (c : Fin (m+1) → Finset V →₀ ℤ) : Finset (Node V (Fin (m+1))) :=
  (program c).core.data ∪ sites univ

theorem loads_fresh : ∀ l ∈ loads c, Disjoint l.help (ground c) ∧
    l.pay ∪ l.base ∪ l.side ⊆ ground c := by
  intro l hl
  obtain ⟨a1,a2,a3,_,a5,_⟩ := loads_inside c l hl
  constructor
  · refine disjoint_left.mpr fun a ha h => ?_
    rcases mem_union.mp h with h | h
    · have := pay_help ((core_names c).1 a h).2
      exact (a5 a ha).elim this.1 this.2.1
    have := site_kind h
    exact (a5 a ha).elim this.2.1 this.2.2.1
  exact union_subset (union_subset (a1.trans subset_union_left) (a2.trans subset_union_right))
    (a3.trans subset_union_right)

theorem ground_nodes : ground c ⊆ (program c).nodes := union_subset (nodes_data c) (nodes_sites c)

theorem program_ground : Ground (program c).nodes (program c).jobs :=
  ⟨(graph_clean c).ground⟩

variable {S : Type} [Fintype S] [Nonempty S] {t w : ℕ}

theorem two_log {t : ℕ} (pos : 0 < t) : 0 < (t:ℝ) * Real.log 2 :=
  mul_pos (by exact_mod_cast pos) (Real.log_pos one_lt_two)

theorem bits_log (t : ℕ) : Real.log (Fintype.card (Bits t)) ≤ (t:ℝ) * Real.log 2 := by
  simp [Bits]

/-- A base code with uniform classes and a layout give a storage set. -/
theorem code_real {b : Node V (Fin (m+1)) → S → Bits t} {n : Finset (Node V (Fin (m+1))) → ℕ}
    (e : Even b n) (pos : 0 < t) {P : Node V (Fin (m+1)) → Finset (Fin w)}
    (lay : Layout c (codeRank b (two_log pos) (bits_log t)) t w P) :
    ∃ r ∈ setSizes (program c).nodes (program c).jobs,
      codeRank b (two_log pos) (bits_log t) (sites univ) + (w:ℝ)/t ≤ r := by
  classical
  have t0 : (0:ℝ) < t := by exact_mod_cast pos
  have l2 := Real.log_pos one_lt_two
  have em (a) : ∃ r : (P a → ZMod 2) →ₗ[ZMod 2] Bits t, Function.Injective r :=
    embed (by simpa [Bits] using lay.small a)
  choose r hr using em
  let d : Node V (Fin (m+1)) → S × (Fin w → ZMod 2) → Bits t :=
    strung (sites univ) b fun a => r a
  -- the helpers
  have step : ∀ l ∈ loads c, ∃ e, ∀ q ∈ l.jobs, ∀ s x, Agree (splice l.help e d) q.2 s x →
      splice l.help e d q.1 s = splice l.help e d q.1 x := by
    intro l hl
    obtain ⟨a1,a2,a3,_,_,_⟩ := loads_inside c l hl
    refine index_code (load_free c hl) fun s => ?_
    refine (strung_few (data_sites a1) a2 a3 hr s).trans ?_
    rw [ZMod.card,card_bits]
    exact room_pow (fibre_pos _ _ _ _) (even_room e _ _ _ _ s.1) (lay.paid l hl)
  obtain ⟨f,old,ob⟩ := install (Z:=ground c)
    (fun (g : Node V (Fin (m+1)) → S × (Fin w → ZMod 2) → Bits t) q =>
      ∀ s x, Agree g q.2 s x → g q.1 s = g q.1 x)
    (by
      intro g h q h1 h2 o s x a
      rw [← h1]
      exact o s x fun b hb => by rw [h2 b hb]; exact a b hb)
    d (loads c) (loads_apart c) loads_fresh step
  have keep {C : Finset (Node V (Fin (m+1)))} (h : C ⊆ ground c) {s x} :
      Agree f C s x ↔ Agree d C s x :=
    forall_congr' fun a => forall_congr' fun ha => by rw [old a (h ha)]
  have string {i s x} (h : Agree f (rowPiece c i).data s x) : s.2 = x.2 := by
    have := (strung_pay (data_sites (row_data c i)) hr).mp
      ((keep ((row_data c i).trans subset_union_left)).mp h)
    funext y
    obtain ⟨a,ha,hy⟩ := lay.full i y
    exact this y (mem_biUnion.mpr ⟨a,ha,hy⟩)
  have o : Obeys (program c).jobs f := by
    intro q hq s x h
    rcases program_jobs c hq with ⟨l,hl,k⟩ | ⟨i,j,h1,h2,_⟩
    · exact ob l hl q k s x h
    rw [h1] at h
    have e := string h
    have m := row_data c j h2
    rw [old _ (mem_union_left _ m)]
    simp only [d,strung,if_neg (disjoint_left.mp (data_sites (Subset.refl _)) m),e]
  refine ⟨_,setSizes_code program_ground o pos (by simp [Bits]),?_⟩
  -- count the words
  have cnt : Fintype.card S ≤ n (sites univ) * (words (sites univ) b).card :=
    words_ge fun s => (e _ s).le
  have big : (words (sites univ) b).card * 2^w ≤ (words (program c).nodes f).card := by
    have := strung_words (X:=sites univ) (N:=(program c).nodes) (b:=b) (f:=f)
      (fun s x ag => (strung_base (Subset.refl _)).mp ((keep subset_union_right).mp
        (ag.sub (nodes_sites c))))
      (fun s x ag => string (i:=0) (ag.sub ((row_data c 0).trans (nodes_data c))))
    rwa [ZMod.card] at this
  have n1 : (0:ℝ) < n (sites univ) := by exact_mod_cast e.pos _
  have S0 := states_pos (S:=S)
  have W0 : (0:ℝ) < (words (sites univ) b).card := by exact_mod_cast words_pos _ _
  rw [codeRank_val,flat_ent (e _),log_div_log]
  have a1 : Real.log (Fintype.card S) ≤ Real.log (n (sites univ)) +
      Real.log (words (sites univ) b).card := by
    rw [← Real.log_mul n1.ne' W0.ne']
    exact Real.log_le_log S0 (by exact_mod_cast cnt)
  have a2 : Real.log (words (sites univ) b).card + w * Real.log 2 ≤
      Real.log (words (program c).nodes f).card := by
    rw [← Real.log_pow,← Real.log_mul W0.ne' (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast big)
  have a3 : (w:ℝ)/t = w * Real.log 2 / (t * Real.log 2) := by field_simp
  rw [a3,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (two_log pos).le

end Compile
end EntGraph
#print axioms EntGraph.Compile.code_real
