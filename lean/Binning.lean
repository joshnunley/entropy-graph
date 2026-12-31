import Storage
import Mathlib.Combinatorics.Pigeonhole

/-! Repair of an approximate storage code. Bin the values of every
coordinate, keep the states whose target values are the only ones in
their bin, then keep one vector of bins. The averages are finite counts. -/
noncomputable section
open Finset
namespace EntGraph
variable {α S A : Type} [Fintype S]

/-- All classes on a set B of coordinates have n B states. -/
def Even (c : α → S → A) (n : Finset α → ℕ) : Prop := ∀ B s, (atom c B s).card = n B

theorem Even.pos [Nonempty S] {c : α → S → A} {n : Finset α → ℕ} (e : Even c n) (B : Finset α) :
    0 < n B := by
  obtain ⟨z⟩ := ‹Nonempty S›
  rw [← e B z]
  exact card_pos.mpr ⟨z,mem_atom.mpr Agree.rfl'⟩

/-- The number of values of D compatible with a value of B. -/
theorem Even.values [DecidableEq α] {c : α → S → A} {n : Finset α → ℕ} (e : Even c n)
    (D B : Finset α) (s : S) : open scoped Classical in
    ((atom c B s).image (word D c)).card * n (D ∪ B) = n B := by
  classical
  rw [← e B s,card_eq_sum_card_image (word D c) (atom c B s),sum_const_nat]
  intro w hw
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  rw [← e (D ∪ B) y]
  congr 1
  ext x
  rw [mem_filter,mem_atom,mem_atom,Agree.union,word_eq]
  have := mem_atom.mp hy
  exact ⟨fun h => ⟨h.2.symm,this.symm.trans h.1⟩,fun h => ⟨this.trans h.2,h.1.symm⟩⟩

theorem collide {X : Type} [Fintype X] [DecidableEq X] {x y : X} (ne : x ≠ y) (q : ℕ) :
    q * (univ.filter fun b : X → Fin q => b x = b y).card ≤ Fintype.card (X → Fin q) := by
  have e : q * (univ.filter fun b : X → Fin q => b x = b y).card =
      ((univ : Finset (Fin q)) ×ˢ (univ.filter fun b : X → Fin q => b x = b y)).card := by
    rw [card_product,card_univ,Fintype.card_fin]
  rw [e,← card_univ]
  refine card_le_card_of_injOn (fun p => Function.update p.2 y p.1) (fun _ _ => mem_univ _) ?_
  rintro ⟨r,b⟩ hb ⟨t,d⟩ hd h
  have hb' := (mem_filter.mp (mem_product.mp hb).2).2
  have hd' := (mem_filter.mp (mem_product.mp hd).2).2
  simp only at h hb' hd'
  have rt : r = t := by simpa using congrFun h y
  have rest (z : X) (hz : z ≠ y) : b z = d z := by simpa [hz] using congrFun h z
  refine Prod.ext rt (funext fun z => ?_)
  by_cases hz : z = y
  · subst hz
    change b z = d z
    rw [← hb',← hd',rest x ne]
  exact rest z hz

section choice
variable [DecidableEq α] [Fintype A]

open scoped Classical in
/-- States whose value at j shares its bin with another value allowed by some request. -/
def spoiled (J : Jobs α) (c : α → S → A) (j : α) {q : ℕ} (b : A → Fin q) : Finset S :=
  univ.filter fun s => ∃ B, (j,B) ∈ J ∧ ∃ v ∈ (atom c B s).image (c j), v ≠ c j s ∧ b v = b (c j s)

theorem choose_bins (J : Jobs α) (c : α → S → A) (j : α) {q K Z : ℕ} (hq : 0 < q)
    (room : K * (J.card * Z) ≤ q) (few : ∀ B, (j,B) ∈ J → ∀ s, open scoped Classical in
      ((atom c B s).image (c j)).card ≤ Z) :
    ∃ b : A → Fin q, K * (spoiled J c j b).card ≤ Fintype.card S := by
  classical
  have _ : NeZero q := ⟨hq.ne'⟩
  by_contra no
  push Not at no
  have total : q * ∑ b : A → Fin q, (spoiled J c j b).card ≤
      Fintype.card S * (J.card * Z) * Fintype.card (A → Fin q) := by
    have one (b : A → Fin q) : (spoiled J c j b).card ≤
        ∑ s, ∑ p ∈ J.filter (fun p => p.1 = j), ∑ v ∈ ((atom c p.2 s).image (c j)).erase (c j s),
          if b v = b (c j s) then 1 else 0 := by
      rw [spoiled,card_filter]
      refine sum_le_sum fun s _ => ?_
      split
      · rename_i h
        obtain ⟨B,hB,v,hv,ne,eq⟩ := h
        refine Nat.succ_le_of_lt (sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨(j,B),mem_filter.mpr ⟨hB,rfl⟩,sum_pos' (fun _ _ => Nat.zero_le _)
            ⟨v,mem_erase.mpr ⟨ne,hv⟩,by simp [eq]⟩⟩)
      exact Nat.zero_le _
    refine (Nat.mul_le_mul_left q (sum_le_sum fun b _ => one b)).trans ?_
    rw [sum_comm,mul_sum]
    have state (s : S) : q * ∑ b : A → Fin q, ∑ p ∈ J.filter (fun p => p.1 = j),
        ∑ v ∈ ((atom c p.2 s).image (c j)).erase (c j s), (if b v = b (c j s) then 1 else 0) ≤
        J.card * Z * Fintype.card (A → Fin q) := by
      rw [sum_comm,mul_sum]
      have req : ∀ p ∈ J.filter (fun p => p.1 = j), q * ∑ b : A → Fin q,
          ∑ v ∈ ((atom c p.2 s).image (c j)).erase (c j s), (if b v = b (c j s) then 1 else 0) ≤
          Z * Fintype.card (A → Fin q) := by
        intro p hp
        obtain ⟨p1,p2⟩ := mem_filter.mp hp
        rw [sum_comm,mul_sum]
        refine (sum_le_card_nsmul _ _ (Fintype.card (A → Fin q)) fun v hv => ?_).trans ?_
        · rw [← card_filter]
          exact collide (ne_of_mem_erase hv) q
        rw [smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans (few p.2 ?_ s))
        rw [← p2]; exact p1
      refine (sum_le_sum req).trans ?_
      rw [sum_const,smul_eq_mul,mul_assoc]
      exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
    refine (sum_le_sum fun s _ => state s).trans ?_
    rw [sum_const,smul_eq_mul,card_univ]
    exact le_of_eq (by ring)
  have big : Fintype.card (A → Fin q) * (Fintype.card S + 1) ≤
      K * ∑ b : A → Fin q, (spoiled J c j b).card := by
    rw [mul_sum,← card_univ (α:=A → Fin q),← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun b _ => no b
  have F : 0 < Fintype.card (A → Fin q) := Fintype.card_pos
  have x1 := Nat.mul_le_mul_left K total
  have x2 := Nat.mul_le_mul_left q big
  have x3 := Nat.mul_le_mul_right (Fintype.card S * Fintype.card (A → Fin q)) room
  have x4 : q * (Fintype.card (A → Fin q) * (Fintype.card S + 1)) ≤
      q * (Fintype.card S * Fintype.card (A → Fin q)) := by nlinarith
  have x5 := Nat.le_of_mul_le_mul_left x4 hq
  nlinarith

end choice

variable [DecidableEq α] [Fintype A]

/-- An even code whose targets take few values given the known coordinates
contains a large set of states that meets all requests exactly. -/
theorem binning [Nonempty S] {c : α → S → A} {n : Finset α → ℕ} (e : Even c n) {M : Finset α}
    {J : Jobs α} (ground : ∀ p ∈ J, p.1 ∈ M) {q : α → ℕ} (hq : ∀ j ∈ M, 0 < q j)
    (room : ∀ p ∈ J, 2 * M.card * (J.card * n p.2) ≤ q p.1 * n ({p.1} ∪ p.2)) :
    ∃ G : Finset S, G.Nonempty ∧ Obeys J (fun a (s : G) => c a s) ∧
      Fintype.card S ≤ 2 * (∏ j ∈ M, q j) * n M * (words M (fun a (s : G) => c a s)).card := by
  classical
  have pick : ∀ j : M, ∃ b : A → Fin (q j),
      2 * M.card * (spoiled J c j b).card ≤ Fintype.card S := by
    intro j
    let Z := (J.filter fun p => p.1 = (j:α)).sup fun p => n p.2 / n ({p.1} ∪ p.2)
    refine choose_bins J c j (Z:=Z) (hq j j.2) ?_ ?_
    · by_cases w : (J.filter fun p => p.1 = (j:α)).Nonempty
      · obtain ⟨p,hp,hz⟩ := exists_mem_eq_sup _ w fun p => n p.2 / n ({p.1} ∪ p.2)
        obtain ⟨h1,h2⟩ := mem_filter.mp hp
        have r := room p h1
        change 2 * M.card * (J.card * Finset.sup _ _) ≤ _
        rw [hz,← h2]
        refine Nat.le_of_mul_le_mul_right (LE.le.trans ?_ r) (e.pos ({p.1} ∪ p.2))
        have d := Nat.div_mul_le_self (n p.2) (n ({p.1} ∪ p.2))
        calc _ = 2 * M.card * (J.card * (n p.2 / n ({p.1} ∪ p.2) * n ({p.1} ∪ p.2))) := by ring
          _ ≤ _ := by gcongr
      rw [not_nonempty_iff_eq_empty] at w
      have : Z = 0 := by unfold Z; rw [w]; simp
      rw [this]; simp
    intro B hB s
    have v := e.values {(j:α)} B s
    have same : ((atom c B s).image (word {(j:α)} c)).card = ((atom c B s).image (c j)).card := by
      refine card_bij' (fun w _ => w ⟨j,by simp⟩) (fun a _ _ => a) ?_ ?_ ?_ ?_
      · intro w hw
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
        exact mem_image.mpr ⟨y,hy,rfl⟩
      · intro a ha
        obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
        refine mem_image.mpr ⟨y,hy,funext fun k => ?_⟩
        have := mem_singleton.mp k.2
        simp [word,this]
      · intro w hw
        funext k
        have : k = ⟨j,by simp⟩ := Subtype.ext (mem_singleton.mp k.2)
        rw [this]
      · intro _ _; rfl
    rw [same] at v
    have : ((atom c B s).image (c j)).card = n B / n ({(j:α)} ∪ B) := by
      rw [← v,Nat.mul_div_cancel _ (e.pos _)]
    rw [this]
    exact le_sup (s:=J.filter fun p => p.1 = (j:α)) (b:=((j:α),B))
      (f:=fun p : α × Finset α => n p.2 / n ({p.1} ∪ p.2)) (mem_filter.mpr ⟨hB,rfl⟩)
  choose b hb using pick
  let bad : Finset S := univ.biUnion fun j : M => spoiled J c j (b j)
  have small : 2 * bad.card ≤ Fintype.card S := by
    rcases Nat.eq_zero_or_pos M.card with z | z
    · have : IsEmpty M := by rw [card_eq_zero.mp z]; infer_instance
      simp [bad]
    have h1 : bad.card ≤ ∑ j : M, (spoiled J c j (b j)).card := card_biUnion_le
    have h2 := sum_le_sum fun j (_ : j ∈ (univ : Finset M)) => hb j
    rw [← mul_sum,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at h2
    have h3 : M.card * (2 * ∑ j : M, (spoiled J c j (b j)).card) ≤ M.card * Fintype.card S := by
      linarith
    have := Nat.le_of_mul_le_mul_left h3 z
    omega
  let good : Finset S := badᶜ
  have large : Fintype.card S ≤ 2 * good.card := by
    have h1 : good.card = Fintype.card S - bad.card := card_compl bad
    have h2 := card_le_univ bad
    rw [h1]
    omega
  let col : S → (∀ j : M, Fin (q j)) := fun s j => b j (c j s)
  have cols : Fintype.card (∀ j : M, Fin (q j)) = ∏ j ∈ M, q j := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact prod_coe_sort M q
  have Q : 0 < ∏ j ∈ M, q j := prod_pos hq
  have s0 : 0 < Fintype.card S := Fintype.card_pos
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun y => (good.filter fun s => col s = y).card)
    (by
      have : ∀ j : M, Nonempty (Fin (q j)) := fun j => ⟨⟨0,hq j j.2⟩⟩
      exact univ_nonempty)
  let G := good.filter fun s => col s = y
  have many : good.card ≤ (∏ j ∈ M, q j) * G.card := by
    rw [card_eq_sum_card_fiberwise (f:=col) (t:=univ) (fun _ _ => mem_univ _),← cols,← card_univ,
      ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => hy x hx
  have Gpos : G.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro z
    rw [z,card_empty,mul_zero] at many
    omega
  refine ⟨G,Gpos,?_,?_⟩
  · rintro ⟨j,B⟩ hp s x h
    by_contra ne
    have jm := ground _ hp
    have gs := (mem_filter.mp s.2)
    have gx := (mem_filter.mp x.2)
    have cs : b ⟨j,jm⟩ (c j x) = b ⟨j,jm⟩ (c j s) := by
      have := gx.2.trans gs.2.symm
      exact congrFun this ⟨j,jm⟩
    apply mem_compl.mp gs.1
    refine mem_biUnion.mpr ⟨⟨j,jm⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,B,hp,c j x,?_,?_,cs⟩⟩
    · exact mem_image.mpr ⟨x,mem_atom.mpr h,rfl⟩
    exact fun t => ne t.symm
  have cl : ∀ s : G, (atom (fun a (s : G) => c a s) M s).card ≤ n M := by
    intro s
    rw [← e M s]
    refine card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
    have h : Agree (fun a (s : G) => c a s) M s x := mem_atom.mp (mem_coe.mp hx)
    exact mem_coe.mpr (mem_atom.mpr fun b hb => h b hb)
  have w := words_ge cl
  rw [Fintype.card_coe] at w
  calc Fintype.card S ≤ 2 * ((∏ j ∈ M, q j) * (n M * (words M (fun a (s : G) => c a s)).card)) :=
        large.trans (Nat.mul_le_mul_left 2 (many.trans (Nat.mul_le_mul_left _ w)))
    _ = _ := by ring

end EntGraph
#print axioms EntGraph.Even.values
#print axioms EntGraph.binning
