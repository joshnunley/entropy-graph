import Count
import Theorem

/-! The number of coordinates and requests, and the affine constants, as explicit sums. -/
noncomputable section
open Finset
namespace EntGraph
open Node
namespace Compile
variable {V : Type} [Fintype V]

section rows
variable {I : Type} [Fintype I] (c : I → Finset V →₀ ℤ)

/-- Sum of g over the weighted lists of branch i, with one for each padding unit. The first
argument of g is the number of base coordinates in the data of a unit. -/
def rowCount (g : ℕ → ℕ → ℕ) (i : I) : ℕ :=
  ∑ A ∈ (c i).support, g (if 0 < c i A then Fintype.card V - A.card else A.card)
      (c i A).natAbs +
    (if minus c i < top c then g 0 (top c - minus c i) else 0) +
    (cap c - 2 * bits c * (tags c i).length)

variable {c}

theorem tags_sum (g : ℕ → ℕ → ℕ) (i : I) [DecidableEq V] [DecidableEq I] :
    ((tags c i).map fun p => g ((term c p).input (sites univ)).card (term c p).num).sum +
      (cap c - 2 * bits c * (tags c i).length) = rowCount c g i := by
  have k : (sites (univ : Finset V) : Finset (Node V I)).card = Fintype.card V := by
    rw [sites,card_map,card_univ]
  have in1 (A : Finset V) : ((term c (i,some A)).input (sites univ)).card =
      if 0 < c i A then Fintype.card V - A.card else A.card := by
    simp only [Term.input,term,decide_eq_true_eq]
    split
    · have sub : (sites A : Finset (Node V I)) ⊆ sites univ :=
        map_subset_map.mpr (subset_univ A)
      rw [card_sdiff_of_subset sub,k,sites,card_map]
    rw [sites,card_map]
  have in2 : ((term c (i,none)).input (sites univ)).card = 0 := by simp [Term.input,term]
  rw [rowCount]
  congr 1
  rw [tags,List.map_append,List.map_map,List.sum_append]
  congr 1
  · rw [← sum_map_toList]
    congr 1
    refine List.map_congr_left fun A _ => ?_
    simp only [Function.comp_def,in1]
    rfl
  split
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,in2]
    rfl
  rfl

variable [DecidableEq V] [DecidableEq I]

theorem parts_data {ps : List (Tag V I)} (nd : ps.Nodup) :
    (Rows.parts (sites univ) (bits c) (ps.map (term c))).data.card =
      (ps.map fun p => wordData (bits c) (term c p).num).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,Rows.parts,Piece.join,List.sum_cons]
    rw [card_union_of_disjoint,ih nd,part_eq,word_data]
    refine disjoint_left.mpr fun a h k => n ?_
    rw [part_eq] at h
    have x := ((word_names p _ _ _ _).1 a h).1
    obtain ⟨⟨q,hq,y⟩,_⟩ := (parts_names ps).1 a k
    rw [x] at y
    exact Option.some.inj y ▸ hq

omit [Fintype V] [Fintype I] in
theorem pad_data (i : I) {js : List ℕ} (nd : js.Nodup) :
    (Rows.padding (js.map fun j => ((.pad i j,.padHelper i j) :
      Node V I × Node V I))).data.card = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,Rows.padding,Piece.join,Piece.token,List.length_cons]
    rw [card_union_of_disjoint,ih nd,card_singleton,add_comm]
    refine disjoint_singleton_left.mpr fun h => n ?_
    obtain ⟨r,hr,e⟩ := (pad_names i js).1 _ h
    cases e
    exact hr

/-- Payloads of branch i. -/
theorem row_card (i : I) :
    (rowPiece c i).data.card = rowCount c (fun _ x => wordData (bits c) x) i := by
  rw [← tags_sum]
  simp only [rowPiece,Branch.piece,Piece.join]
  rw [card_union_of_disjoint]
  · refine congrArg₂ (· + ·) (parts_data (tags_nodup i)) ?_
    exact (pad_data i List.nodup_range).trans List.length_range
  refine disjoint_left.mpr fun a h k => ?_
  obtain ⟨j,_,rfl⟩ := (pad_names i _).1 a k
  obtain ⟨⟨p,_,e⟩,_⟩ := (parts_names _).1 _ h
  simp [tag] at e

theorem load_sum (f : Load (Node V I) → ℕ) (g : ℕ → ℕ → ℕ)
    (w : ∀ (p : Tag V I) A B x, ((wordLoads p A B (bits c) x).map f).sum = g A.card x)
    (one : ∀ i j, f ⟨{.pad i j},∅,∅,{.padHelper i j}⟩ = 1) (i : I) :
    ((branchLoads c i).map f).sum = rowCount c g i := by
  rw [← tags_sum,branchLoads,List.map_append,List.sum_append]
  congr 1
  · induction tags c i with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,tagLoads,w]
      rfl
  rw [padLoads,List.map_map]
  simp [Function.comp_def,one]

theorem row_apart {i j : I} (h : i ≠ j) :
    Disjoint (rowPiece c i).data (rowPiece c j).data := by
  refine disjoint_left.mpr fun a k l => h ?_
  exact Option.some.inj (((row_names i).1 a k).1.symm.trans ((row_names j).1 a l).1)

theorem pack_card {is : List I} (nd : is.Nodup) :
    (pack (is.map (rowPiece c))).data.card = (is.map fun i => (rowPiece c i).data.card).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,pack,Piece.join,List.sum_cons]
    rw [card_union_of_disjoint,ih nd]
    refine disjoint_left.mpr fun a h k => n ?_
    have x := ((row_names i).1 a h).1
    obtain ⟨⟨q,hq,y⟩,_⟩ := (pack_names is).1 a k
    rw [x] at y
    exact Option.some.inj y ▸ hq

end rows

variable [DecidableEq V] {m : ℕ} (c : Fin (m+1) → Finset V →₀ ℤ)

theorem fin_sum (f : Fin (m+1) → ℕ) : ((List.finRange (m+1)).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_eq_map,List.sum_ofFn]

theorem all_sum (f : Load (Node V (Fin (m+1))) → ℕ) (g : ℕ → ℕ → ℕ)
    (w : ∀ (p : Tag V (Fin (m+1))) A B x,
      ((wordLoads p A B (bits c) x).map f).sum = g A.card x)
    (one : ∀ i j, f ⟨{.pad i j},∅,∅,{.padHelper i j}⟩ = 1) :
    (((List.finRange (m+1)).flatMap (branchLoads c)).map f).sum = ∑ i, rowCount c g i := by
  rw [← fin_sum]
  induction List.finRange (m+1) with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,load_sum f g w one i]
    rfl

/-- The exact number of coordinates before the share replacement. -/
theorem nodes_card : (program c).nodes.card = Fintype.card V + 1 +
    ∑ i, (rowCount c (fun _ x => wordData (bits c) x) i +
      rowCount c (fun _ x => wordHelp (bits c) x) i) := by
  have k := core_loads c
  have names := core_names c
  have X : (sites (univ : Finset V) : Finset (Node V (Fin (m+1)))).card = Fintype.card V := by
    rw [sites,card_map,card_univ]
  have aux : (program c).core.aux.card =
      ∑ i, rowCount c (fun _ x => wordHelp (bits c) x) i := by
    rw [list_card Load.help (fun a => ⟨k.aux a,fun ⟨l,hl,h⟩ => k.help l hl h⟩) k.apart]
    exact all_sum c (fun l => l.help.card) _ (fun p A B x => word_help p A B _ x) fun _ _ => rfl
  have data : (program c).core.data.card =
      ∑ i, rowCount c (fun _ x => wordData (bits c) x) i := by
    rw [program_core,pack_card (List.nodup_finRange _),fin_sum]
    exact sum_congr rfl fun i _ => row_card i
  have d1 : Disjoint (program c).core.data (sites univ) :=
    disjoint_left.mpr fun a h k => (site_kind k).1 (names.1 a h).2
  have d2 : Disjoint (program c).core.aux ((program c).core.data ∪ sites univ) := by
    refine disjoint_left.mpr fun a h k => ?_
    rcases mem_union.mp k with k | k
    · exact (pay_help (names.1 a k).2).1 (names.2 a h).2
    exact (site_kind k).2.1 (names.2 a h).2
  have d3 : Disjoint ((program c).core.aux ∪ ((program c).core.data ∪ sites univ))
      ({.joint} : Finset (Node V (Fin (m+1)))) := by
    refine disjoint_singleton_right.mpr fun h => ?_
    rcases mem_union.mp h with h | h
    · exact (names.2 _ h).2
    rcases mem_union.mp h with h | h
    · exact (names.1 _ h).2
    exact (site_kind h).2.2.1 rfl
  change ((program c).core.aux ∪ ((program c).core.data ∪ sites univ) ∪ {.joint}).card = _
  rw [card_union_of_disjoint d3,card_union_of_disjoint d2,card_union_of_disjoint d1,aux,data,X,
    card_singleton,sum_add_distrib]
  omega

theorem help_nonempty {l : Load (Node V (Fin (m+1)))} (hl : l ∈ loads c) :
    l.help.Nonempty := by
  have word (p : Tag V (Fin (m+1))) (A B : Finset (Node V (Fin (m+1)))) (n x : ℕ) :
      ∀ l ∈ wordLoads p A B n x, l.help.Nonempty := by
    induction n generalizing x with
    | zero => simp [wordLoads]
    | succ n ih =>
      have three (T : Finset (Node V (Fin (m+1)))) :
          ∀ l ∈ Loads.three T ((wire p).step n) (2*n), l.help.Nonempty := by
        simp [Loads.three]
      intro l hl
      rw [wordLoads] at hl
      split at hl
      · rcases List.mem_append.mp hl with hl | hl
        · rcases List.mem_append.mp hl with hl | hl
          · exact ih _ l hl
          rw [List.mem_singleton.mp hl]
          exact singleton_nonempty _
        exact three _ l hl
      exact (List.mem_append.mp hl).elim (ih _ l) (three _ l)
  rw [loads,List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact singleton_nonempty _
  obtain ⟨i,_,hl⟩ := List.mem_flatMap.mp hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨p,_,hl⟩ := List.mem_flatMap.mp hl
    exact word _ _ _ _ _ l hl
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  exact singleton_nonempty _

/-- The exact number of requests. The last term counts the cycle. -/
theorem jobs_card : (program c).jobs.card = Fintype.card V + 1 +
    ∑ i, (rowCount c (fun _ x => wordHelp (bits c) x) i +
      rowCount c (fun a x => wordAsk a (bits c) x) i) +
    if m = 0 then 0 else ∑ i, rowCount c (fun _ x => wordData (bits c) x) i := by
  have k := core_loads c
  have names := core_names c
  have X : (sites (univ : Finset V) : Finset (Node V (Fin (m+1)))).card = Fintype.card V := by
    rw [sites,card_map,card_univ]
  have fresh : ∀ l ∈ loads c, ∀ r ∈ loads c, Disjoint l.help (r.pay ∪ r.base ∪ r.side) := by
    intro l hl r hr
    obtain ⟨_,_,_,_,a5,_⟩ := loads_inside c l hl
    obtain ⟨a1,a2,a3,_⟩ := loads_inside c r hr
    refine disjoint_left.mpr fun a ha h => ?_
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · have := pay_help (names.1 a (a1 h)).2
        exact (a5 a ha).elim this.1 this.2.1
      have := site_kind (a2 h)
      exact (a5 a ha).elim this.2.1 this.2.2.1
    have := site_kind (a3 h)
    exact (a5 a ha).elim this.2.1 this.2.2.1
  have one : ∀ l ∈ loads c, l.jobs.card = l.help.card + (l.pay.card + l.base.card) := by
    intro l hl
    obtain ⟨a1,a2,a3,a4,_⟩ := loads_inside c l hl
    have d1 : Disjoint (program c).core.data (sites univ) :=
      disjoint_left.mpr fun a h k => (site_kind k).1 (names.1 a h).2
    exact load_card (d1.mono a1 a2) (d1.mono a1 a3) a4 (fresh l hl l hl)
  let P : Jobs (Node V (Fin (m+1))) := capacity (sites univ) {.joint} ∅ ∪ (program c).core.jobs
  have mem : ∀ q, q ∈ P ↔ ∃ l ∈ loads c, q ∈ l.jobs := by
    intro q
    rw [mem_union,loads,List.exists_mem_cons_iff,k.jobs,Load.jobs,empty_union]
  have pw : (loads c).Pairwise fun l r => Disjoint l.jobs r.jobs := by
    refine (loads_apart c).imp_of_mem fun hl hr h => ?_
    exact jobs_apart (help_nonempty c hl) h (fresh _ hl _ hr) (fresh _ hr _ hl)
  have cardP : P.card = Fintype.card V + 1 +
      ∑ i, (rowCount c (fun _ x => wordHelp (bits c) x) i +
        rowCount c (fun a x => wordAsk a (bits c) x) i) := by
    rw [list_card Load.jobs mem pw,List.map_congr_left one,loads,List.map_cons,List.sum_cons]
    change _ + (((List.finRange (m+1)).flatMap (branchLoads c)).map fun l =>
      l.help.card + (l.pay.card + l.base.card)).sum = _
    rw [List.sum_map_add,all_sum c (fun l => l.help.card) (fun _ x => wordHelp (bits c) x)
      (fun p A B x => word_help p A B _ x) fun _ _ => rfl,
      all_sum c (fun l => l.pay.card + l.base.card) (fun a x => wordAsk a (bits c) x)
      (fun p A B x => word_ask p A B _ x) fun _ _ => rfl,sum_add_distrib,X,card_singleton,
      card_empty]
    omega
  let R := path (program c).firstPart.data (program c).firstPart.data (program c).later
  have later : (program c).later = (List.finRange m).map fun i => rowPiece c i.succ := by
    rw [Program.later,program,List.map_map]
    rfl
  have cardR : R.card = if m = 0 then 0 else
      ∑ i, rowCount c (fun _ x => wordData (bits c) x) i := by
    simp only [← row_card]
    change (path (rowPiece c 0).data (rowPiece c 0).data (program c).later).card = _
    rw [later]
    cases m with
    | zero => simp [path,ask]
    | succ m =>
      rw [if_neg m.succ_ne_zero,List.finRange_succ,List.map_cons,path]
      have ne (i : Fin (m+1)) : Disjoint (rowPiece c i.succ).data (rowPiece c 0).data :=
        row_apart (Fin.succ_ne_zero i)
      obtain ⟨u,v⟩ := path_card (A:=(rowPiece c (0:Fin (m+1)).succ).data)
        (B:=(rowPiece c 0).data)
        (ps:=((List.finRange m).map Fin.succ).map fun i => rowPiece c i.succ) (ne 0).symm
        (by
          intro p hp
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
          exact row_apart fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h))
        (by
          intro p hp
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
          exact ne i)
        (by
          rw [List.pairwise_map,List.pairwise_map]
          refine (List.nodup_finRange m).imp fun h => row_apart fun e => h ?_
          exact Fin.succ_injective _ (Fin.succ_injective _ e))
      rw [card_union_of_disjoint,ask_card (ne 0),u,Fin.sum_univ_succ,Fin.sum_univ_succ,
        List.map_map,List.map_map,← List.ofFn_eq_map,List.sum_ofFn]
      · simp only [Function.comp_def]
        omega
      refine disjoint_left.mpr fun q h1 h2 => ?_
      have h := (mem_sdiff.mp (mem_ask.mp h1).1).1
      rcases v q h2 with h' | ⟨p,hp,h'⟩
      · exact disjoint_left.mp (ne 0) h h'
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact disjoint_left.mp (row_apart fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h).symm)
        h h'
  change (P ∪ R).card = _
  rw [card_union_of_disjoint,cardP,cardR]
  refine disjoint_left.mpr fun q h1 h2 => ?_
  obtain ⟨l,hl,h⟩ := (mem q).mp h1
  obtain ⟨⟨i,hi⟩,D,⟨j,rfl⟩,hj,_⟩ := path_jobs (P:=fun D => ∃ i, D = (rowPiece c i).data)
    ⟨0,rfl⟩ ⟨0,rfl⟩ (by
      intro p hp
      rw [later] at hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨i.succ,rfl⟩) q h2
  obtain ⟨_,_,_,_,a5,_⟩ := loads_inside c l hl
  have away : ∀ a ∈ l.help, ∀ i, a ∉ (rowPiece c i).data := fun a ha i h => by
    have := pay_help ((row_names i).1 a h).2
    exact (a5 a ha).elim this.1 this.2.1
  rw [Load.jobs,capacity,mem_union,mem_ask,mem_ask] at h
  rcases h with ⟨h,_⟩ | ⟨_,e⟩
  · exact away _ (mem_sdiff.mp h).1 j hj
  obtain ⟨x,hx⟩ := help_nonempty c hl
  refine away x hx i ?_
  rw [← hi,e]
  exact mem_union_left _ hx

end Compile
end EntGraph
#print axioms EntGraph.Compile.nodes_card
#print axioms EntGraph.Compile.jobs_card
