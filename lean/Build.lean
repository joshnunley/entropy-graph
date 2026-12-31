import Compile
import Bundles

/-! All capacities of the compiled program, and its graph of receivers. -/
noncomputable section
open Finset
namespace EntGraph
open Node
variable {V I : Type} [DecidableEq V] [DecidableEq I]

namespace Compile
section rows
variable [Fintype V] [Fintype I] {c : I → Finset V →₀ ℤ}

/-- The capacities of a list of weighted wires. -/
def tagLoads (c : I → Finset V →₀ ℤ) (p : Tag V I) : List (Load (Node V I)) :=
  wordLoads p ((term c p).input (sites univ)) (term c p).side (bits c) (term c p).num

theorem part_eq (p : Tag V I) : (term c p).part (sites univ) (bits c) =
    (wire p).word ((term c p).input (sites univ)) (term c p).side (bits c) (term c p).num := by
  rw [Term.part,term_wire]

omit [DecidableEq V] [DecidableEq I] in
theorem side_sites (p : Tag V I) : (term c p).side ⊆ (sites univ : Finset (Node V I)) := by
  unfold Term.side
  split
  · obtain ⟨i,_ | A⟩ := p
    · exact empty_subset _
    exact map_subset_map.mpr (subset_univ A)
  exact empty_subset _

theorem input_sites (p : Tag V I) :
    (term c p).input (sites univ) ⊆ (sites univ : Finset (Node V I)) := by
  unfold Term.input
  split
  · exact sdiff_subset
  obtain ⟨i,_ | A⟩ := p
  · exact empty_subset _
  exact map_subset_map.mpr (subset_univ A)

theorem input_side (p : Tag V I) :
    Disjoint ((term c p).input (sites univ)) (term c p).side := by
  unfold Term.input Term.side
  split
  · exact sdiff_disjoint
  exact disjoint_empty_right _

theorem tag_loads (p : Tag V I) :
    Loads ((term c p).part (sites univ) (bits c)) (sites univ) (tagLoads c p) := by
  rw [part_eq]
  exact word_loads p (input_sites p) (side_sites p) (input_side p) _ _

theorem parts_names (ps : List (Tag V I)) :
    (∀ a ∈ (Rows.parts (sites univ) (bits c) (ps.map (term c))).data,
      (∃ p ∈ ps, a.tag = some p) ∧ a.Pay) ∧
    (∀ a ∈ (Rows.parts (sites univ) (bits c) (ps.map (term c))).aux,
      (∃ p ∈ ps, a.tag = some p) ∧ a.Help) := by
  induction ps with
  | nil => simp [Rows.parts,Piece.nil]
  | cons p ps ih =>
    obtain ⟨u,v⟩ := word_names p ((term c p).input (sites univ)) (term c p).side (bits c)
      (term c p).num
    rw [← part_eq] at u v
    simp only [List.map_cons,Rows.parts,Piece.join,mem_union,List.exists_mem_cons_iff]
    constructor
    · rintro a (h | h)
      · exact ⟨.inl (u a h).1,(u a h).2.2⟩
      exact ⟨.inr (ih.1 a h).1,(ih.1 a h).2⟩
    rintro a (h | h)
    · exact ⟨.inl (v a h).1,(v a h).2.2⟩
    exact ⟨.inr (ih.2 a h).1,(ih.2 a h).2⟩

theorem parts_loads {ps : List (Tag V I)} (nd : ps.Nodup) :
    Loads (Rows.parts (sites univ) (bits c) (ps.map (term c))) (sites univ)
      (ps.flatMap (tagLoads c)) := by
  induction ps with
  | nil => exact Loads.nil
  | cons p ps ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    refine (tag_loads p).join (ih nd) (disjoint_left.mpr fun a h k => n ?_)
    rw [part_eq] at h
    have x := ((word_names p _ _ _ _).2 a h).1
    obtain ⟨⟨q,hq,y⟩,_⟩ := (parts_names ps).2 a k
    rw [x] at y
    exact Option.some.inj y ▸ hq

def padLoads (i : I) (js : List ℕ) : List (Load (Node V I)) :=
  js.map fun j => ⟨{.pad i j},∅,∅,{.padHelper i j}⟩

omit [Fintype V] [Fintype I] in
theorem pad_names (i : I) (js : List ℕ) :
    (∀ a ∈ (Rows.padding (js.map fun j => ((.pad i j,.padHelper i j) :
      Node V I × Node V I))).data, ∃ j ∈ js, a = .pad i j) ∧
    (∀ a ∈ (Rows.padding (js.map fun j => ((.pad i j,.padHelper i j) :
      Node V I × Node V I))).aux, ∃ j ∈ js, a = .padHelper i j) := by
  induction js with
  | nil => simp [Rows.padding,Piece.nil]
  | cons j js ih =>
    simp only [List.map_cons,Rows.padding,Piece.join,Piece.token,mem_union,mem_singleton,
      List.exists_mem_cons_iff]
    exact ⟨fun a h => h.imp id (ih.1 a),fun a h => h.imp id (ih.2 a)⟩

omit [Fintype I] in
theorem pad_loads (i : I) {js : List ℕ} (nd : js.Nodup) :
    Loads (Rows.padding (js.map fun j => ((.pad i j,.padHelper i j) : Node V I × Node V I)))
      (sites univ) (padLoads i js) := by
  induction js with
  | nil => exact Loads.nil
  | cons j js ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    refine (Loads.token _ _ (empty_subset _) (empty_subset _) (disjoint_empty_left _)).join
      (ih nd) (disjoint_left.mpr fun a h k => n ?_)
    obtain ⟨r,hr,rfl⟩ := (pad_names i js).2 a k
    rw [Piece.token,mem_singleton] at h
    cases h
    exact hr

def branchLoads (c : I → Finset V →₀ ℤ) (i : I) : List (Load (Node V I)) :=
  (tags c i).flatMap (tagLoads c) ++
    padLoads i (List.range (cap c - 2 * bits c * (tags c i).length))

/-- The piece of branch i. -/
def rowPiece (c : I → Finset V →₀ ℤ) (i : I) : Piece (Node V I) :=
  (branch c i).piece (sites univ) (bits c)

theorem row_names (i : I) : (∀ a ∈ (rowPiece c i).data, a.row = some i ∧ a.Pay) ∧
    (∀ a ∈ (rowPiece c i).aux, a.row = some i ∧ a.Help) := by
  obtain ⟨u,v⟩ := parts_names (c:=c) (tags c i)
  obtain ⟨s,t⟩ := pad_names (V:=V) i (List.range (cap c - 2 * bits c * (tags c i).length))
  simp only [rowPiece,Branch.piece,Piece.join,mem_union,branch,pads]
  constructor
  · rintro a (h | h)
    · obtain ⟨⟨p,hp,e⟩,k⟩ := u a h
      exact ⟨(row_tag e).trans (congrArg some (tags_row hp)),k⟩
    obtain ⟨j,_,rfl⟩ := s a h
    exact ⟨rfl,trivial⟩
  rintro a (h | h)
  · obtain ⟨⟨p,hp,e⟩,k⟩ := v a h
    exact ⟨(row_tag e).trans (congrArg some (tags_row hp)),k⟩
  obtain ⟨j,_,rfl⟩ := t a h
  exact ⟨rfl,trivial⟩

theorem row_loads (i : I) : Loads (rowPiece c i) (sites univ) (branchLoads c i) := by
  refine (parts_loads (tags_nodup i)).join (pad_loads i List.nodup_range)
    (disjoint_left.mpr fun a h k => ?_)
  obtain ⟨j,_,rfl⟩ := (pad_names i _).2 a k
  obtain ⟨⟨p,_,e⟩,_⟩ := (parts_names _).2 _ h
  simp [tag] at e

theorem pack_names (is : List I) :
    (∀ a ∈ (pack (is.map (rowPiece c))).data, (∃ i ∈ is, a.row = some i) ∧ a.Pay) ∧
    (∀ a ∈ (pack (is.map (rowPiece c))).aux, (∃ i ∈ is, a.row = some i) ∧ a.Help) := by
  induction is with
  | nil => simp [pack,Piece.nil]
  | cons i is ih =>
    obtain ⟨u,v⟩ := row_names (c:=c) i
    simp only [List.map_cons,pack,Piece.join,mem_union,List.exists_mem_cons_iff]
    constructor
    · rintro a (h | h)
      · exact ⟨.inl (u a h).1,(u a h).2⟩
      exact ⟨.inr (ih.1 a h).1,(ih.1 a h).2⟩
    rintro a (h | h)
    · exact ⟨.inl (v a h).1,(v a h).2⟩
    exact ⟨.inr (ih.2 a h).1,(ih.2 a h).2⟩

theorem pack_loads {is : List I} (nd : is.Nodup) :
    Loads (pack (is.map (rowPiece c))) (sites univ) (is.flatMap (branchLoads c)) := by
  induction is with
  | nil => exact Loads.nil
  | cons i is ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    refine (row_loads i).join (ih nd) (disjoint_left.mpr fun a h k => n ?_)
    have x := ((row_names i).2 a h).1
    obtain ⟨⟨q,hq,y⟩,_⟩ := (pack_names is).2 a k
    rw [x] at y
    exact Option.some.inj y ▸ hq

theorem pack_data {is : List I} {i : I} (h : i ∈ is) :
    (rowPiece c i).data ⊆ (pack (is.map (rowPiece c))).data := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact subset_union_left
    exact (ih h).trans subset_union_right

end rows
end Compile

/-- Cycle requests ask for a payload of one branch given all payloads of another. -/
theorem path_jobs {α : Type} [DecidableEq α] {A B : Finset α} {ps : List (Piece α)}
    {P : Finset α → Prop} (a : P A) (b : P B) (h : ∀ p ∈ ps, P p.data) :
    ∀ q ∈ path A B ps, P q.2 ∧ ∃ D, P D ∧ q.1 ∈ D ∧ q.1 ∉ q.2 := by
  have one {C D : Finset α} (c : P C) (d : P D) :
      ∀ q ∈ ask D C, P q.2 ∧ ∃ D, P D ∧ q.1 ∈ D ∧ q.1 ∉ q.2 := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact ⟨c,D,d,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  induction ps generalizing A with
  | nil => exact one a b
  | cons p ps ih =>
    intro q hq
    rcases mem_union.mp hq with hq | hq
    · exact one a (h p (by simp)) q hq
    exact ih (h p (by simp)) (fun r hr => h r (by simp [hr])) q hq

namespace Compile
variable [Fintype V] {m : ℕ} (c : Fin (m+1) → Finset V →₀ ℤ)

/-- The storage problem of the paper for the integer forms c 0, ..., c m. -/
def program : Program (Node V (Fin (m+1))) where
  X := sites univ
  joint := .joint
  n := bits c
  k := cap c
  N := top c
  first := branch c 0
  rest := (List.finRange m).map fun i => branch c i.succ

omit [DecidableEq V] in
theorem program_rows : (program c).rows = (List.finRange (m+1)).map (branch c) := by
  simp [Program.rows,program,List.finRange_succ,Function.comp_def]

omit [DecidableEq V] in
theorem mem_rows {q : Branch (Node V (Fin (m+1)))} :
    q ∈ (program c).rows ↔ ∃ i, branch c i = q := by
  simp [program_rows]

theorem program_good : (program c).Good := by
  intro q hq
  obtain ⟨i,rfl⟩ := (mem_rows c).mp hq
  exact branch_good i

theorem program_core : (program c).core = pack ((List.finRange (m+1)).map (rowPiece c)) := by
  rw [Program.core,Program.allParts,program_rows,List.map_map]
  rfl

/-- All capacities of the program. -/
def loads : List (Load (Node V (Fin (m+1)))) :=
  ⟨∅,sites univ,∅,{.joint}⟩ :: (List.finRange (m+1)).flatMap (branchLoads c)

theorem core_loads : Loads (program c).core (sites univ)
    ((List.finRange (m+1)).flatMap (branchLoads c)) := by
  rw [program_core]
  exact pack_loads (List.nodup_finRange _)

theorem core_names : (∀ a ∈ (program c).core.data, (∃ i, a.row = some i) ∧ a.Pay) ∧
    (∀ a ∈ (program c).core.aux, (∃ i, a.row = some i) ∧ a.Help) := by
  rw [program_core]
  obtain ⟨u,v⟩ := pack_names (c:=c) (List.finRange (m+1))
  exact ⟨fun a h => ⟨(u a h).1.imp fun _ k => k.2,(u a h).2⟩,
    fun a h => ⟨(v a h).1.imp fun _ k => k.2,(v a h).2⟩⟩

/-- A request comes from a capacity or from the cycle. -/
theorem program_jobs {q : Node V (Fin (m+1)) × Finset (Node V (Fin (m+1)))}
    (h : q ∈ (program c).jobs) : (∃ l ∈ loads c, q ∈ l.jobs) ∨
      ∃ i j, q.2 = (rowPiece c i).data ∧ q.1 ∈ (rowPiece c j).data ∧ q.1 ∉ q.2 := by
  rcases mem_union.mp h with h | h
  · refine .inl ?_
    rw [loads,List.exists_mem_cons_iff]
    refine (mem_union.mp h).imp (fun h => ?_) ((core_loads c).jobs q).mp
    rw [Load.jobs,empty_union]
    exact h
  refine .inr ?_
  have := path_jobs (P:=fun D => ∃ i, D = (rowPiece c i).data) ⟨0,rfl⟩ ⟨0,rfl⟩ (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact ⟨i.succ,rfl⟩) q h
  obtain ⟨⟨i,hi⟩,D,⟨j,rfl⟩,k,l⟩ := this
  exact ⟨i,j,hi,k,l⟩

theorem job_loads {l : Load (Node V (Fin (m+1)))} (hl : l ∈ loads c) {q}
    (h : q ∈ l.jobs) : q ∈ (program c).jobs := by
  refine mem_union_left _ ?_
  rw [loads,List.mem_cons] at hl
  rcases hl with rfl | hl
  · refine mem_union_left _ ?_
    rw [Load.jobs,empty_union] at h
    exact h
  exact mem_union_right _ (((core_loads c).jobs q).mpr ⟨l,hl,h⟩)

omit [DecidableEq V] in
theorem site_kind {a : Node V (Fin (m+1))} (h : a ∈ (sites univ : Finset (Node V (Fin (m+1))))) :
    ¬ a.Pay ∧ ¬ a.Help ∧ a ≠ .joint ∧ ∀ m, a ≠ .share m := by
  obtain ⟨v,_,rfl⟩ := mem_sites.mp h
  simp [Pay,Help]

omit [DecidableEq V] [Fintype V] in
theorem pay_help {a : Node V (Fin (m+1))} (h : a.Pay) :
    ¬ a.Help ∧ a ≠ .joint ∧ ∀ m, a ≠ .share m := by
  cases a <;> simp_all [Pay,Help]

/-- Helpers are fresh and every capacity stays inside the program. -/
theorem loads_inside : ∀ l ∈ loads c, l.pay ⊆ (program c).core.data ∧ l.base ⊆ sites univ ∧
    l.side ⊆ sites univ ∧ Disjoint l.base l.side ∧ (∀ a ∈ l.help, a.Help ∨ a = .joint) ∧
    l.help ⊆ (program c).nodes := by
  have k := core_loads c
  intro l hl
  rw [loads,List.mem_cons] at hl
  rcases hl with rfl | hl
  · refine ⟨empty_subset _,Subset.refl _,empty_subset _,disjoint_empty_right _,?_,?_⟩
    · intro a ha
      exact .inr (mem_singleton.mp ha)
    exact subset_union_right
  refine ⟨k.pay l hl,k.base l hl,k.side l hl,k.part l hl,?_,?_⟩
  · intro a ha
    exact .inl ((core_names c).2 a (k.help l hl ha)).2
  exact (k.help l hl).trans (subset_union_left.trans subset_union_left)

theorem loads_apart : (loads c).Pairwise fun l r => Disjoint l.help r.help := by
  have k := core_loads c
  refine List.pairwise_cons.mpr ⟨fun l hl => ?_,k.apart⟩
  rw [disjoint_singleton_left]
  intro h
  exact ((core_names c).2 _ (k.help l hl h)).2

theorem row_data (i : Fin (m+1)) : (rowPiece c i).data ⊆ (program c).core.data := by
  rw [program_core]
  exact pack_data (List.mem_finRange i)

end Compile
end EntGraph
#print axioms EntGraph.Compile.program_good
#print axioms EntGraph.Compile.program_jobs
#print axioms EntGraph.Compile.loads_inside
