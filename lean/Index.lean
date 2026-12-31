import Sizes

/-! Index coding on a directed graph. Vertex v wants its own message. It
sees the messages at G v and one common broadcast. -/
noncomputable section
open Finset Module
namespace EntGraph
variable {W : Type} [Fintype W]

/-- Every vertex recovers its message from the broadcast and its out-neighbors. -/
def Decodes {A Q : Type} (G : W → Finset W) (enc : (W → A) → Q) : Prop :=
  ∀ v, ∃ dec : Q → (G v → A) → A, ∀ x, dec (enc x) (fun u => x u) = x v

/-- Rates of codes with M broadcast values for messages of t bits. -/
def codeRates (G : W → Finset W) : Set ℝ :=
  {r | ∃ (t M : ℕ) (enc : (W → Bits t) → Fin M), 0 < t ∧ Decodes G enc ∧ r = Real.logb 2 M / t}

/-- Rates of linear broadcasts of b symbols for messages of t symbols. -/
def linearRates (F : Type) [Field F] (G : W → Finset W) : Set ℝ :=
  {r | ∃ (t b : ℕ) (enc : (W → Fin t → F) →ₗ[F] (Fin b → F)), 0 < t ∧ Decodes G enc ∧
    r = (b:ℝ) / t}

/-- Linear rates over all finite fields. -/
def fieldRates (G : W → Finset W) : Set ℝ :=
  {r | ∃ (F : Type) (_ : Field F) (_ : Finite F), r ∈ linearRates F G}

/-- The recovery requests of a graph, one per vertex. -/
def arcs [DecidableEq W] (G : W → Finset W) : Jobs W := univ.image fun v => (v,G v)

/-- Total ranks of polymatroids with singleton ranks at most one in which every
vertex is determined by its out-neighbors. -/
def graphRanks [DecidableEq W] (G : W → Finset W) : Set ℝ :=
  {r | ∃ h : Rank W, (∀ v, h ({v} ∪ G v) = h (G v)) ∧ r = h univ}

def codeRate (G : W → Finset W) : ℝ := sInf (codeRates G)
def linearRate (F : Type) [Field F] (G : W → Finset W) : ℝ := sInf (linearRates F G)
def fieldRate (G : W → Finset W) : ℝ := sInf (fieldRates G)
def shannonRate [DecidableEq W] (G : W → Finset W) : ℝ := Fintype.card W - sSup (graphRanks G)

variable {G : W → Finset W}

omit [Fintype W] in
theorem decodes_iff {A Q : Type} [Nonempty A] {enc : (W → A) → Q} : Decodes G enc ↔
    ∀ v x y, enc x = enc y → (∀ u ∈ G v, x u = y u) → x v = y v := by
  classical
  refine forall_congr' fun v => ⟨?_,fun h => ?_⟩
  · rintro ⟨dec,hd⟩ x y e a
    rw [← hd x,← hd y,e]
    exact congrArg _ (funext fun u => a u u.2)
  refine ⟨fun q s => if e : ∃ x, enc x = q ∧ ∀ u : G v, x u = s u then e.choose v
    else Classical.arbitrary A,fun x => ?_⟩
  have e : ∃ y, enc y = enc x ∧ ∀ u : G v, y u = x u := ⟨x,rfl,fun _ => rfl⟩
  simp only [dif_pos e]
  exact h _ _ e.choose_spec.1 fun u hu => e.choose_spec.2 ⟨u,hu⟩

omit [Fintype W] in
/-- Any alphabet with 2^t letters and any finite set of broadcast values may be used. -/
theorem codeRates_of {A Q : Type} [Fintype A] [Fintype Q] {t : ℕ} (pos : 0 < t)
    (size : Fintype.card A = 2^t) {enc : (W → A) → Q} (d : Decodes G enc) :
    Real.logb 2 (Fintype.card Q) / t ∈ codeRates G := by
  have e : Bits t ≃ A := Fintype.equivOfCardEq (by simp [Bits,size])
  have _ : Nonempty A := ⟨e 0⟩
  refine ⟨t,Fintype.card Q,fun x => Fintype.equivFin Q (enc fun v => e (x v)),pos,?_,rfl⟩
  refine decodes_iff.mpr fun v x y h a => e.injective ?_
  exact decodes_iff.mp d v _ _ ((Fintype.equivFin Q).injective h) fun u hu => congrArg e (a u hu)

variable [DecidableEq W]

theorem arcs_ground : Ground (univ : Finset W) (arcs G) :=
  ⟨fun _ _ => ⟨mem_univ _,subset_univ _⟩⟩

theorem obeys_arcs {S A : Type} {c : W → S → A} : Obeys (arcs G) c ↔
    ∀ v s x, Agree c (G v) s x → c v s = c v x := by
  simp [Obeys,arcs]

theorem graphRanks_eq : graphRanks G = rankSizes univ (arcs G) := by
  ext r
  refine exists_congr fun h => and_congr_left fun _ => ?_
  simp [Valid,arcs,Rank.Gets,Rank.cond,sub_eq_zero]

theorem arcs_set {t : ℕ} (pos : 0 < t) {C : Finset (W → Bits t)} (ne : C.Nonempty)
    (o : ∀ v, ∀ x ∈ C, ∀ y ∈ C, (∀ u ∈ G v, x u = y u) → x v = y v) :
    Real.logb 2 C.card / t ∈ setSizes univ (arcs G) := by
  have _ := ne.to_subtype
  have k := setSizes_code (arcs_ground (G:=G)) (S:=C) (c:=fun v x => x.1 v)
    (obeys_arcs.mpr fun v s x h => o v s s.2 x x.2 h) pos (by simp [Bits])
  rwa [words_inj fun x y h => Subtype.ext (funext fun v => word_eq.mp h v (mem_univ v)),
    Fintype.card_coe] at k

theorem set_arcs {r : ℝ} (h : r ∈ setSizes univ (arcs G)) : ∃ (t : ℕ) (C : Finset (W → Bits t)),
    0 < t ∧ C.Nonempty ∧ (∀ v, ∀ x ∈ C, ∀ y ∈ C, (∀ u ∈ G v, x u = y u) → x v = y v) ∧
      r = Real.logb 2 C.card / t := by
  obtain ⟨t,C,pos,ne,o,rfl⟩ := h
  let e : (↥(univ : Finset W) → Bits t) ↪ (W → Bits t) :=
    ⟨fun x v => x ⟨v,mem_univ v⟩,fun x y h => funext fun v => congrFun h v⟩
  refine ⟨t,C.map e,pos,ne.map,?_,by rw [card_map]⟩
  intro v x hx y hy h
  obtain ⟨x,mx,rfl⟩ := mem_map.mp hx
  obtain ⟨y,my,rfl⟩ := mem_map.mp hy
  have := obeys_arcs.mp o v ⟨x,mx⟩ ⟨y,my⟩ fun u hu => by
    simp only [read_mem _ (mem_univ _)]
    exact h u hu
  simp only [read_mem _ (mem_univ _)] at this
  exact this

end EntGraph
#print axioms EntGraph.decodes_iff
#print axioms EntGraph.set_arcs
