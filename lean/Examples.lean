import Integral
import Copy
import Free

/-! The two examples of Section 5, with exact numbers of vertices and rates. -/
noncomputable section
open Finset
namespace EntGraph
open Compile

/-- The four rates of the compiled graph, once the parameters and optima are known. -/
theorem rates {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] {m : ℕ}
    {z : Fin (m+1) → Finset V → ℤ} (h : ∀ i, z i ∅ = 0) {L N : ℕ} {a : ℚ}
    (hL : bits (cleared (ints z)) = L) (size : nodesOf z L + jobsOf z L = N)
    (const : 2 * (nodesOf z L : ℚ) - 1 - capOf z L - topOf z / 2^L = a) :
    ∃ G : Fin N → Finset (Fin N), (∀ v, v ∉ G v) ∧
      codeRate G = a - best (ints z) (entropic V) / 2^L ∧
      (∀ (F : Type) [Field F] [Finite F],
        linearRate F G = a - best (ints z) (linear F V) / 2^L) ∧
      fieldRate G = a - best (ints z) (fields V) / 2^L ∧
      shannonRate G = a - best (ints z) (polymatroids V) / 2^L := by
  obtain ⟨n,G,hn,loop,r1,r2,r3,r4⟩ := main (ints z)
  rw [size_ints h hL,size] at hn
  subst hn
  rw [constA_ints h hL,const,constB_ints hL] at r1 r3 r4
  simp only [constA_ints h hL,const,constB_ints hL] at r2
  have e (R : ℝ) : (a:ℝ) - ((1 / 2^L : ℚ) : ℝ) * R = a - R / 2^L := by
    push_cast
    ring
  simp only [e] at r1 r2 r3 r4
  exact ⟨G,loop,r1,r2,r3,r4⟩

theorem best_eq {V : Type} [DecidableEq V] [Fintype V] {m : ℕ}
    {q : Fin (m+1) → Finset V →₀ ℚ} {K : Set (Table V)} {R : ℝ} {k : Table V} (hk : k ∈ unit K)
    (at_k : ∀ i, R ≤ form (q i) k) (up : ∀ h ∈ unit K, ∃ i, form (q i) h ≤ R) :
    best q K = R := by
  have le : ∀ r ∈ least q '' unit K, r ≤ R := by
    rintro _ ⟨h,hh,rfl⟩
    obtain ⟨i,hi⟩ := up h hh
    exact (inf'_le _ (mem_univ i)).trans hi
  refine le_antisymm (csSup_le ⟨_,k,hk,rfl⟩ le) ?_
  exact (le_inf'_iff _ _ |>.mpr fun i _ => at_k i).trans (le_csSup ⟨R,le⟩ ⟨k,hk,rfl⟩)

/-- The forms h1, h2, h12 - h1, h12 - h2. -/
def branches (i : Fin (3+1)) (A : Finset (Fin 2)) : ℤ :=
  if i = 0 then if A = {0} then 1 else 0
  else if i = 1 then if A = {1} then 1 else 0
  else if i = 2 then if A = {0,1} then 1 else if A = {0} then -1 else 0
  else if A = {0,1} then 1 else if A = {1} then -1 else 0

theorem branches_forms (h : Table (Fin 2)) : form (ints branches 0) h = h {0} ∧
    form (ints branches 1) h = h {1} ∧ form (ints branches 2) h = h {0,1} - h {0} ∧
      form (ints branches 3) h = h {0,1} - h {1} := by
  have s0 : (univ.filter fun A => branches 0 A ≠ 0) = {{0}} := by decide
  have s1 : (univ.filter fun A => branches 1 A ≠ 0) = {{1}} := by decide
  have s2 : (univ.filter fun A => branches 2 A ≠ 0) = {{0,1},{0}} := by decide
  have s3 : (univ.filter fun A => branches 3 A ≠ 0) = {{0,1},{1}} := by decide
  have n0 : ({0,1} : Finset (Fin 2)) ∉ ({{0}} : Finset (Finset (Fin 2))) := by decide
  have n1 : ({0,1} : Finset (Fin 2)) ∉ ({{1}} : Finset (Finset (Fin 2))) := by decide
  have v0 : branches 0 {0} = 1 := by decide
  have v1 : branches 1 {1} = 1 := by decide
  have v2 : branches 2 {0,1} = 1 := by decide
  have v3 : branches 2 {0} = -1 := by decide
  have v4 : branches 3 {0,1} = 1 := by decide
  have v5 : branches 3 {1} = -1 := by decide
  refine ⟨?_,?_,?_,?_⟩
  · rw [form_ints,s0,sum_singleton,v0]
    push_cast; ring
  · rw [form_ints,s1,sum_singleton,v1]
    push_cast; ring
  · rw [form_ints,s2,sum_insert n0,sum_singleton,v2,v3]
    push_cast; ring
  rw [form_ints,s3,sum_insert n1,sum_singleton,v4,v5]
  push_cast; ring

/-- Four branches: a graph on 462 vertices with rate 2397/8 in all four senses. -/
theorem four_branches : ∃ G : Fin 462 → Finset (Fin 462), (∀ v, v ∉ G v) ∧
    codeRate G = 2397/8 ∧ (∀ (F : Type) [Field F] [Finite F], linearRate F G = 2397/8) ∧
      fieldRate G = 2397/8 ∧ shannonRate G = 2397/8 := by
  have z : ∀ i, branches i ∅ = 0 := by decide
  have hL : bits (cleared (ints branches)) = 2 :=
    bits_ints z (by norm_num) (by decide +kernel) (.inr (by decide +kernel))
  have opt {K : Set (Table (Fin 2))} (hK : free (Fin 2) ∈ unit K) :
      best (ints branches) K = 1/2 := by
    have all : (univ : Finset (Fin 2)) = {0,1} := by decide
    refine best_eq hK (fun i => ?_) fun h hh => ?_
    · obtain ⟨a,b,c,d⟩ := branches_forms (free (Fin 2))
      have c1 : ({0} : Finset (Fin 2)).card = 1 := by decide
      have c2 : ({1} : Finset (Fin 2)).card = 1 := by decide
      have c3 : ({0,1} : Finset (Fin 2)).card = 2 := by decide
      simp only [free,c1,c2,c3,Fintype.card_fin] at a b c d
      fin_cases i
      · exact (by rw [a]; norm_num : (1/2:ℝ) ≤ form (ints branches 0) (free (Fin 2)))
      · exact (by rw [b]; norm_num : (1/2:ℝ) ≤ form (ints branches 1) (free (Fin 2)))
      · exact (by rw [c]; norm_num : (1/2:ℝ) ≤ form (ints branches 2) (free (Fin 2)))
      exact (by rw [d]; norm_num : (1/2:ℝ) ≤ form (ints branches 3) (free (Fin 2)))
    have one := hh.2
    rw [all] at one
    obtain ⟨a,_,c,_⟩ := branches_forms h
    rcases le_total (h {0}) (1/2) with k | k
    · exact ⟨0,by rw [a]; exact k⟩
    exact ⟨2,by rw [c,one]; linarith⟩
  obtain ⟨G,loop,r1,r2,r3,r4⟩ := rates (N:=462) (a:=1199/4) z hL (by decide +kernel) (by
    have a : nodesOf branches 2 = 155 := by decide +kernel
    have b : capOf branches 2 = 9 := by decide +kernel
    have c : topOf branches = 1 := by decide +kernel
    rw [a,b,c]; norm_num)
  refine ⟨G,loop,?_,fun F _ _ => ?_,?_,?_⟩
  · rw [r1,opt free_entropic]; norm_num
  · rw [r2,opt (free_linear F)]; norm_num
  · rw [r3,opt free_fields]; norm_num
  rw [r4,opt free_poly]; norm_num

/-- The coefficients of psi. -/
def psiOf (_ : Fin (0+1)) (A : Finset (Fin 4)) : ℤ :=
  if A = {0} then 2 else if A = {1} then 2 else if A = {0,1} then -3 else if A = {2} then 1
  else if A = {0,2} then -3 else if A = {1,2} then -3 else if A = {0,1,2} then 4
  else if A = {0,3} then -1 else if A = {1,3} then -1 else if A = {0,1,3} then 1
  else if A = {2,3} then 1 else 0

theorem psi_form (h : Table (Fin 4)) (i : Fin (0+1)) : form (ints psiOf i) h = psi h := by
  have s : (univ.filter fun A => psiOf i A ≠ 0) =
      {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{0,3},{1,3},{0,1,3},{2,3}} := by
    fin_cases i; decide +kernel
  have v : ∀ i, psiOf i {0} = 2 ∧ psiOf i {1} = 2 ∧ psiOf i {0,1} = -3 ∧ psiOf i {2} = 1 ∧
      psiOf i {0,2} = -3 ∧ psiOf i {1,2} = -3 ∧ psiOf i {0,1,2} = 4 ∧ psiOf i {0,3} = -1 ∧
      psiOf i {1,3} = -1 ∧ psiOf i {0,1,3} = 1 ∧ psiOf i {2,3} = 1 := by decide
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11⟩ := v i
  rw [form_ints,s,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,
    v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,psi]
  push_cast
  ring

/-- Four times the polymatroid with Psi = 1/4. -/
def tight (A : Finset (Fin 4)) : ℕ :=
  if A = ∅ then 0 else if A.card = 1 then 2 else if A = {2,3} then 4 else if A.card = 2 then 3
  else 4

theorem tight_poly : (fun A => (tight A : ℝ) / 4) ∈ unit (polymatroids (Fin 4)) := by
  have z : tight ∅ = 0 := by decide
  have o : tight univ = 4 := by decide
  have mo : ∀ A B : Finset (Fin 4), A ⊆ B → tight A ≤ tight B := by decide +kernel
  have su : ∀ A B : Finset (Fin 4), tight (A ∪ B) + tight (A ∩ B) ≤ tight A + tight B := by
    decide +kernel
  refine ⟨⟨by simp [z],fun A B h => ?_,fun A B => ?_⟩,by simp [o]⟩
  · have : (tight A : ℝ) ≤ tight B := by exact_mod_cast mo A B h
    change (tight A : ℝ) / 4 ≤ tight B / 4
    linarith
  have : (tight (A ∪ B) : ℝ) + tight (A ∩ B) ≤ tight A + tight B := by exact_mod_cast su A B
  linarith

/-- The Shannon certificate of Section 5. -/
theorem psi_poly {h : Table (Fin 4)} (k : h ∈ unit (polymatroids (Fin 4))) : psi h ≤ 1/4 := by
  obtain ⟨⟨z,mo,su⟩,one⟩ := k
  have sub (A B C D : Finset (Fin 4)) (e : A ∪ B = C ∧ A ∩ B = D) : h C + h D ≤ h A + h B := by
    rw [← e.1,← e.2]
    exact su A B
  have all : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  rw [all] at one
  have m0 := mo (show ({1,2,3} : Finset (Fin 4)) ≤ {0,1,2,3} by decide)
  have m1 := mo (show ({0,2,3} : Finset (Fin 4)) ≤ {0,1,2,3} by decide)
  have m2 := mo (show ({0,1,3} : Finset (Fin 4)) ≤ {0,1,2,3} by decide)
  have m3 := mo (show ({0,1,2} : Finset (Fin 4)) ≤ {0,1,2,3} by decide)
  have i1 := sub {0,2} {1,2} {0,1,2} {2} (by decide)
  have i2 := sub {0,1} {1,2} {0,1,2} {1} (by decide)
  have i3 := sub {0,1} {0,2} {0,1,2} {0} (by decide)
  have i4 := sub {0,3} {1,3} {0,1,3} {3} (by decide)
  have i5 := sub {0,1} {1,3} {0,1,3} {1} (by decide)
  have i6 := sub {0,1} {0,3} {0,1,3} {0} (by decide)
  have i7 := sub {0,2,3} {1,2,3} {0,1,2,3} {2,3} (by decide)
  have i8 := sub {2} {3} {2,3} ∅ (by decide)
  have i9 := sub {0,2} {0,3} {0,2,3} {0} (by decide)
  have i10 := sub {1,2} {1,3} {1,2,3} {1} (by decide)
  rw [z] at i8
  rw [psi]
  linarith

theorem psi_entropic {h : Table (Fin 4)} (k : h ∈ entropic (Fin 4)) : psi h ≤ 0 := by
  have cont : Continuous psi := by
    unfold psi
    fun_prop
  refine closure_minimal (t:={h | psi h ≤ 0}) ?_ (isClosed_le cont continuous_const) k
  rintro _ ⟨r,hr,_,⟨S,A,_,_,p,x,l,rfl⟩,rfl⟩
  have e : psi (r • fun B => ent p x B / Real.log 2) = r / Real.log 2 * psi (ent p x) := by
    simp only [psi,Pi.smul_apply,smul_eq_mul]
    ring
  change psi _ ≤ 0
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hr (Real.log_pos one_lt_two).le)
    (zhang_yeung l x)

/-- A graph on 1867 vertices whose rates agree for unrestricted codes, linear codes over
every finite field and linear codes over varying fields. The Shannon bound is smaller by
exactly 1/128. -/
theorem shannon_gap : ∃ G : Fin 1867 → Finset (Fin 1867), (∀ v, v ∉ G v) ∧
    codeRate G = 37365/32 ∧ (∀ (F : Type) [Field F] [Finite F], linearRate F G = 37365/32) ∧
      fieldRate G = 37365/32 ∧ shannonRate G = 37365/32 - 1/128 := by
  have z : ∀ i, psiOf i ∅ = 0 := by decide
  have hL : bits (cleared (ints psiOf)) = 5 :=
    bits_ints z (by norm_num) (by decide +kernel) (.inr (by decide +kernel))
  have at_free : psi (free (Fin 4)) = 0 := by
    have c1 (a : Fin 4) : ({a} : Finset (Fin 4)).card = 1 := card_singleton a
    have c2 : ({0,1} : Finset (Fin 4)).card = 2 := by decide
    have c3 : ({0,2} : Finset (Fin 4)).card = 2 := by decide
    have c4 : ({1,2} : Finset (Fin 4)).card = 2 := by decide
    have c5 : ({0,1,2} : Finset (Fin 4)).card = 3 := by decide
    have c6 : ({0,3} : Finset (Fin 4)).card = 2 := by decide
    have c7 : ({1,3} : Finset (Fin 4)).card = 2 := by decide
    have c8 : ({0,1,3} : Finset (Fin 4)).card = 3 := by decide
    have c9 : ({2,3} : Finset (Fin 4)).card = 2 := by decide
    simp only [psi,free,c1,c2,c3,c4,c5,c6,c7,c8,c9]
    push_cast
    ring
  have opt {K : Set (Table (Fin 4))} (hK : free (Fin 4) ∈ unit K) (le : K ⊆ entropic (Fin 4)) :
      best (ints psiOf) K = 0 := by
    refine best_eq hK (fun i => by rw [psi_form,at_free]) fun h hh => ⟨0,?_⟩
    rw [psi_form]
    exact psi_entropic (le hh.1)
  have shannon : best (ints psiOf) (polymatroids (Fin 4)) = 1/4 := by
    refine best_eq tight_poly (fun i => ?_) fun h hh => ⟨0,by rw [psi_form]; exact psi_poly hh⟩
    have t : tight {0} = 2 ∧ tight {1} = 2 ∧ tight {0,1} = 3 ∧ tight {2} = 2 ∧ tight {0,2} = 3 ∧
        tight {1,2} = 3 ∧ tight {0,1,2} = 4 ∧ tight {0,3} = 3 ∧ tight {1,3} = 3 ∧
          tight {0,1,3} = 4 ∧ tight {2,3} = 4 := by decide
    obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11⟩ := t
    rw [psi_form]
    simp only [psi,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11]
    norm_num
  obtain ⟨G,loop,r1,r2,r3,r4⟩ := rates (N:=1867) (a:=37365/32) z hL (by decide +kernel) (by
    have a : nodesOf psiOf 5 = 640 := by decide +kernel
    have b : capOf psiOf 5 = 111 := by decide +kernel
    have c : topOf psiOf = 11 := by decide +kernel
    rw [a,b,c]; norm_num)
  refine ⟨G,loop,?_,fun F _ _ => ?_,?_,?_⟩
  · rw [r1,opt free_entropic fun _ h => h]; norm_num
  · rw [r2,opt (free_linear F) (linear_entropic F)]; norm_num
  · rw [r3,opt free_fields fields_entropic]; norm_num
  rw [r4,shannon]; norm_num

end EntGraph
#print axioms EntGraph.four_branches
#print axioms EntGraph.psi_poly
#print axioms EntGraph.shannon_gap
