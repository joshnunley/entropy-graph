import Theorem

/-! The graph of Theorem 1 has at most a cubic number of vertices in the number
of bits of the input. -/
noncomputable section
open Finset
namespace EntGraph

/-- Sites, list entries, listed sets with their sizes, and the bits of all
numerators and denominators. -/
def inputBits {V : Type} [Fintype V] {m : ℕ} (q : Fin (m+1) → Finset V →₀ ℚ) : ℕ :=
  Fintype.card V + (m+1) + ∑ i, ∑ A ∈ (q i).support,
    (1 + A.card + Nat.size (q i A).num.natAbs + Nat.size (q i A).den)

theorem sum_lt_prod {β : Type} (s : Finset β) (x : β → ℕ) : ∑ a ∈ s, x a < ∏ a ∈ s, (1 + x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s n ih =>
    rw [sum_insert n,prod_insert n,add_mul,one_mul]
    have : x a ≤ x a * ∏ a ∈ s, (1 + x a) := Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt ih)
    omega

theorem prod_size {β : Type} (s : Finset β) (x : β → ℕ) :
    ∏ a ∈ s, (1 + x a) ≤ 2 ^ ∑ a ∈ s, Nat.size (x a) := by
  rw [← prod_pow_eq_pow_sum]
  refine prod_le_prod' fun a _ => ?_
  have := Nat.lt_size_self (x a)
  omega

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} (q : Fin (m+1) → Finset V →₀ ℚ)

omit [DecidableEq V] [Fintype V] in
theorem denominator_size : denominator q ≤
    2 ^ ∑ i, ∑ A ∈ (q i).support, Nat.size (q i A).den := by
  rw [denominator,← prod_pow_eq_pow_sum]
  refine prod_le_prod' fun i _ => ?_
  refine le_trans (prod_le_prod' fun A _ => ?_) (prod_size (q i).support fun A => (q i A).den)
  omega

omit [Fintype V] in
theorem cleared_support (i : Fin (m+1)) : (cleared q i).support ⊆ (q i).support := by
  intro A hA
  rw [Finsupp.mem_support_iff] at hA ⊢
  intro k
  apply hA
  by_cases e : A = ∅
  · simp [cleared,e]
  simp [cleared,Finsupp.erase_ne e,k]

omit [Fintype V] in
theorem cleared_abs (i : Fin (m+1)) (A : Finset V) :
    (cleared q i A).natAbs ≤ denominator q * (q i A).num.natAbs := by
  by_cases e : A = ∅
  · simp [cleared,e]
  have h := cleared_val q i e
  have k : (cleared q i A) * ((q i A).den : ℤ) = denominator q * (q i A).num := by
    have d : ((q i A).den : ℚ) ≠ 0 := by exact_mod_cast (q i A).den_ne_zero
    have := Rat.mul_den_eq_num (q i A)
    have : ((cleared q i A : ℤ) : ℚ) * (q i A).den = denominator q * (q i A).num := by
      rw [h,mul_assoc,this]
    exact_mod_cast this
  have := congrArg Int.natAbs k
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at this
  rw [← this]
  exact Nat.le_mul_of_pos_right _ (q i A).den_pos

theorem bits_small : bits (cleared q) ≤ inputBits q := by
  refine max_le (by unfold inputBits; omega) (Nat.size_le.mpr ?_)
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup (univ : Finset (Fin (m+1))) univ_nonempty
    fun i => plus (cleared q) i + minus (cleared q) i
  rw [hi,← abs_sum]
  have a : ∑ A ∈ (cleared q i).support, (cleared q i A).natAbs ≤
      denominator q * ∑ A ∈ (q i).support, (q i A).num.natAbs := by
    rw [mul_sum]
    exact (sum_le_sum fun A _ => cleared_abs q i A).trans
      (sum_le_sum_of_subset (cleared_support q i))
  refine a.trans_lt ?_
  have b := (sum_lt_prod (q i).support fun A => (q i A).num.natAbs).trans_le (prod_size _ _)
  refine (Nat.mul_lt_mul_of_le_of_lt (denominator_size q) b (by positivity)).trans_le ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  have one : ∑ A ∈ (q i).support, Nat.size (q i A).num.natAbs ≤
      ∑ j, ∑ A ∈ (q j).support, Nat.size (q j A).num.natAbs :=
    single_le_sum (f:=fun j => ∑ A ∈ (q j).support, Nat.size (q j A).num.natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine (Nat.add_le_add_left one _).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum fun j _ => ?_).trans (Nat.le_add_left _ _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun A _ => by omega

omit [Fintype V] in
theorem tags_length (i : Fin (m+1)) :
    (tags (cleared q) i).length ≤ ∑ _A ∈ (q i).support, 1 + 1 := by
  have a := card_le_card (cleared_support q i)
  rw [tags,List.length_append,List.length_map,length_toList,← card_eq_sum_ones]
  split <;> simp <;> omega

theorem tags_total : ∑ i, (tags (cleared q) i).length ≤ inputBits q := by
  refine (sum_le_sum fun i _ => tags_length q i).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have : ∑ i, ∑ _A ∈ (q i).support, 1 ≤ ∑ i, ∑ A ∈ (q i).support,
      (1 + A.card + Nat.size (q i A).num.natAbs + Nat.size (q i A).den) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => by omega
  unfold inputBits
  omega

theorem cap_small : cap (cleared q) ≤ 1 + 2 * inputBits q * inputBits q := by
  unfold cap
  refine Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (bits_small q)) ?_) 1
  refine Finset.sup_le fun i _ => ?_
  exact (single_le_sum (f:=fun i => (tags (cleared q) i).length) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans (tags_total q)

/-- Equation (10) for the compiled graph. -/
theorem size_exact : (graph (cleared q)).vertices.card ≤ 2 * (Fintype.card V + 1) +
    (∑ i, (tags (cleared q) i).length) * bits (cleared q) *
      (Fintype.card V + 4 * bits (cleared q) + 22) + 5 * (m+1) * cap (cleared q) := by
  have h := Program.size_graph (program_good (cleared q)) (graph_clean (cleared q))
  have x : (program (cleared q)).X.card = Fintype.card V := by
    change (sites univ).card = _
    rw [sites,card_map,card_univ]
  have r : (program (cleared q)).rows.length = m+1 := by simp [program_rows]
  have t : (program (cleared q)).count = ∑ i, (tags (cleared q) i).length := by
    rw [Program.count,program_rows,List.map_map]
    simp only [Function.comp_def,branch,List.length_map]
    rw [← List.ofFn_eq_map,List.sum_ofFn]
  rw [x,r,t] at h
  exact h

/-- A cubic bound in the number of input bits. -/
theorem size_small : (graph (cleared q)).vertices.card ≤
    15 * inputBits q ^ 3 + 22 * inputBits q ^ 2 + 7 * inputBits q + 2 := by
  have v : Fintype.card V ≤ inputBits q := by unfold inputBits; omega
  have w : m + 1 ≤ inputBits q := by unfold inputBits; omega
  have b := bits_small q
  have t := tags_total q
  have k := cap_small q
  refine (size_exact q).trans ?_
  generalize inputBits q = B at *
  calc _ ≤ 2 * (B + 1) + B * B * (B + 4 * B + 22) + 5 * B * (1 + 2 * B * B) := by gcongr
    _ = _ := by ring

end Compile

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} (q : Fin (m+1) → Finset V →₀ ℚ)

/-- The cubic polynomial of the size bound. -/
def cubic (B : ℕ) : ℕ := 15 * B^3 + 22 * B^2 + 7 * B + 2

/-- The affine constants are dyadic rationals with few bits. -/
theorem constants_small : ∃ (x : ℤ) (y : ℕ), constA q = x / 2^inputBits q ∧
    constB q = y / 2^inputBits q ∧ |constA q| ≤ 2 * cubic (inputBits q) ∧
      constB q ≤ 2^inputBits q := by
  have b := bits_small q
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le b
  have p : (2:ℚ)^inputBits q = 2^bits (cleared q) * 2^e := by rw [← pow_add,← he]
  have d2 : denominator q ≤ 2^inputBits q := by
    refine (denominator_size q).trans (Nat.pow_le_pow_right two_pos ?_)
    refine (sum_le_sum fun j _ => ?_).trans (Nat.le_add_left _ _)
    exact sum_le_sum fun A _ => by omega
  refine ⟨(2 * (program (cleared q)).nodes.card - 1 - cap (cleared q)) * 2^inputBits q -
    top (cleared q) * 2^e,denominator q * 2^e,?_,?_,?_,?_⟩
  · rw [constA,p]
    push_cast
    rw [p]
    field_simp
  · rw [constB,p]
    push_cast
    field_simp
  · have t : (top (cleared q) : ℚ) / 2^bits (cleared q) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (top_lt (c:=cleared q)).le
    have t0 : (0:ℚ) ≤ (top (cleared q) : ℚ) / 2^bits (cleared q) := by positivity
    have n : ((program (cleared q)).nodes.card : ℚ) ≤ cubic (inputBits q) := by
      have h : (graph (cleared q)).M.card ≤ (graph (cleared q)).vertices.card := by
        rw [(graph_clean (cleared q)).size]
        exact Nat.le_add_right _ _
      exact_mod_cast h.trans (size_small q)
    have k : (cap (cleared q) : ℚ) ≤ 1 + 2 * inputBits q * inputBits q := by
      exact_mod_cast cap_small q
    have B : (1:ℚ) ≤ inputBits q := by
      have : 1 ≤ inputBits q := by unfold inputBits; omega
      exact_mod_cast this
    have c0 : (0:ℚ) ≤ (cap (cleared q) : ℚ) := by positivity
    have n0 : (0:ℚ) ≤ ((program (cleared q)).nodes.card : ℚ) := by positivity
    rw [abs_le,constA]
    unfold cubic
    push_cast
    unfold cubic at n
    push_cast at n
    have B3 : (0:ℚ) ≤ (inputBits q:ℚ)^3 := by positivity
    constructor <;> nlinarith
  rw [constB,div_le_iff₀ (by positivity)]
  have o : (1:ℚ) ≤ 2^bits (cleared q) := one_le_pow₀ one_le_two
  have d3 : (denominator q : ℚ) ≤ 2^inputBits q := by exact_mod_cast d2
  nlinarith

end Compile

open Compile
/-- Theorem 1 with its size bound, without the running time. For every nonempty list of
rational forms there are one directed loopless graph and rational numbers a, b with b > 0
such that all four rates of the graph are a - b R_K. The number of vertices is at most a
cubic polynomial in the number B of input bits, and a and b are multiples of 1/2^B with
absolute values at most 2 cubic(B) and 2^B. -/
theorem theorem_one {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] {m : ℕ}
    (q : Fin (m+1) → Finset V →₀ ℚ) :
    ∃ (n : ℕ) (G : Fin n → Finset (Fin n)) (a b : ℚ),
      (∀ v, v ∉ G v) ∧ 0 < b ∧
      codeRate G = a - b * best q (entropic V) ∧
      (∀ (F : Type) [Field F] [Finite F], linearRate F G = a - b * best q (linear F V)) ∧
      fieldRate G = a - b * best q (fields V) ∧
      shannonRate G = a - b * best q (polymatroids V) ∧
      n ≤ cubic (inputBits q) ∧
      ∃ (x : ℤ) (y : ℕ), a = x / 2^inputBits q ∧ b = y / 2^inputBits q ∧
        |a| ≤ 2 * cubic (inputBits q) ∧ b ≤ 2^inputBits q := by
  obtain ⟨n,G,rfl,h1,h3,h4,h5,h6⟩ := main q
  exact ⟨_,G,constA q,constB q,h1,constB_pos q,h3,h4,h5,h6,size_small q,constants_small q⟩

/-- In Theorem 1 every optimum is attained. -/
theorem optima {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] {m : ℕ}
    (q : Fin (m+1) → Finset V →₀ ℚ) :
    IsGreatest (least q '' unit (entropic V)) (best q (entropic V)) ∧
    (∀ (F : Type) [Field F], IsGreatest (least q '' unit (linear F V)) (best q (linear F V))) ∧
    IsGreatest (least q '' unit (fields V)) (best q (fields V)) ∧
    IsGreatest (least q '' unit (polymatroids V)) (best q (polymatroids V)) :=
  ⟨best_max q isClosed_closure entropic_poly entropic_unit,
    fun F _ => best_max q isClosed_closure (linearCone_poly F) (linear_unit F),
    best_max q isClosed_closure fields_poly fields_unit,
    best_max q poly_closed (fun _ h => h) poly_unit⟩

end EntGraph
#print axioms EntGraph.theorem_one
#print axioms EntGraph.optima
#print axioms EntGraph.Compile.size_exact
