import Build
import Graph

/-! The compiled requests satisfy the hypotheses of the share replacement. -/
noncomputable section
open Finset
namespace EntGraph
open Node

theorem capacity_ground {α : Type} [DecidableEq α] {A H B : Finset α} {q : α × Finset α}
    (h : q ∈ capacity A H B) : q.1 ∈ A ∪ H ∧ q.2 ⊆ A ∪ H ∪ B := by
  rcases mem_union.mp h with h | h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    refine ⟨mem_union_right _ (mem_sdiff.mp hi).1,?_⟩
    exact union_subset_union subset_union_left (Subset.refl _)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  refine ⟨mem_union_left _ (mem_sdiff.mp hi).1,?_⟩
  exact union_subset_union subset_union_right (Subset.refl _)

theorem capacity_data {α : Type} [DecidableEq α] {A H B : Finset α} {a : α} (h : a ∈ A)
    (n : a ∉ H ∪ B) : ∃ q ∈ capacity A H B, q.1 = a :=
  ⟨(a,H ∪ B),mem_union_right _ (mem_image.mpr ⟨a,mem_sdiff.mpr ⟨h,n⟩,rfl⟩),rfl⟩

theorem capacity_help {α : Type} [DecidableEq α] {A H B : Finset α} {a : α} (h : a ∈ H)
    (n : a ∉ A ∪ B) : ∃ q ∈ capacity A H B, q.1 = a :=
  ⟨(a,A ∪ B),mem_union_left _ (mem_image.mpr ⟨a,mem_sdiff.mpr ⟨h,n⟩,rfl⟩),rfl⟩

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} (c : Fin (m+1) → Finset V →₀ ℤ)

/-- A fresh share name for every request. -/
def label (q : Node V (Fin (m+1)) × Finset (Node V (Fin (m+1)))) : Node V (Fin (m+1)) :=
  if h : q ∈ (program c).jobs then .share ((program c).jobs.equivFin ⟨q,h⟩) else .joint

/-- The storage problem with one receiver at every vertex. -/
def graph : Lift (Node V (Fin (m+1))) := (program c).graph (label c)

theorem nodes_data : (program c).core.data ⊆ (program c).nodes :=
  subset_union_left.trans (subset_union_right.trans subset_union_left)

theorem nodes_sites : sites univ ⊆ (program c).nodes := by
  have : (program c).X ⊆ (program c).nodes :=
    subset_union_right.trans (subset_union_right.trans subset_union_left)
  exact this

theorem nodes_kind {a : Node V (Fin (m+1))} (h : a ∈ (program c).nodes) : ∀ m, a ≠ .share m := by
  rcases mem_union.mp h with h | h
  · rcases mem_union.mp h with h | h
    · have := ((core_names c).2 a h).2
      cases a <;> simp_all [Help]
    rcases mem_union.mp h with h | h
    · exact (pay_help ((core_names c).1 a h).2).2.2
    exact (site_kind h).2.2.2
  rw [mem_singleton.mp h]
  intro m e
  cases e

theorem load_free {l : Load (Node V (Fin (m+1)))} (hl : l ∈ loads c) :
    Disjoint l.help (l.pay ∪ l.base ∪ l.side) := by
  obtain ⟨a1,a2,a3,_,a5,_⟩ := loads_inside c l hl
  rw [disjoint_left]
  intro a ha h
  simp only [mem_union] at h
  rcases h with (h | h) | h
  · have := pay_help ((core_names c).1 a (a1 h)).2
    exact (a5 a ha).elim this.1 this.2.1
  · have := site_kind (a2 h)
    exact (a5 a ha).elim this.2.1 this.2.2.1
  have := site_kind (a3 h)
  exact (a5 a ha).elim this.2.1 this.2.2.1

theorem graph_clean : (graph c).Clean where
  ground q hq := by
    rcases program_jobs c hq with ⟨l,hl,h⟩ | ⟨i,j,h1,h2,_⟩
    · obtain ⟨a1,a2,a3,_,_,a6⟩ := loads_inside c l hl
      obtain ⟨g1,g2⟩ := capacity_ground h
      have d : l.pay ∪ l.base ∪ l.help ⊆ (program c).nodes :=
        union_subset (union_subset (a1.trans (nodes_data c)) (a2.trans (nodes_sites c))) a6
      exact ⟨d g1,g2.trans (union_subset d (a3.trans (nodes_sites c)))⟩
    rw [h1]
    exact ⟨nodes_data c (row_data c j h2),(row_data c i).trans (nodes_data c)⟩
  demand a ha := by
    have done {l : Load (Node V (Fin (m+1)))} (hl : l ∈ loads c)
        (h : ∃ q ∈ l.jobs, q.1 = a) : ∃ q ∈ (graph c).old, q.1 = a := by
      obtain ⟨q,h,e⟩ := h
      exact ⟨q,job_loads c hl h,e⟩
    have help {l : Load (Node V (Fin (m+1)))} (hl : l ∈ loads c) (h : a ∈ l.help) :
        ∃ q ∈ (graph c).old, q.1 = a :=
      done hl (capacity_help h (disjoint_left.mp (load_free c hl) h))
    have head : ⟨∅,sites univ,∅,{.joint}⟩ ∈ loads c := List.mem_cons_self
    have k := core_loads c
    rcases mem_union.mp ha with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨l,hl,h⟩ := k.aux a h
        exact help (List.mem_cons_of_mem _ hl) h
      rcases mem_union.mp h with h | h
      · obtain ⟨l,hl,h⟩ := k.data a h
        have hl := List.mem_cons_of_mem ⟨∅,sites univ,∅,{.joint}⟩ hl
        refine done hl (capacity_data (mem_union_left _ h) ?_)
        rw [mem_union,not_or]
        have f := load_free c hl
        refine ⟨fun x => disjoint_left.mp f x (mem_union_left _ (mem_union_left _ h)),fun x => ?_⟩
        obtain ⟨a1,_,a3,_⟩ := loads_inside c l hl
        exact (site_kind (a3 x)).1 ((core_names c).1 a (a1 h)).2
      refine done head (capacity_data (mem_union_right _ h) ?_)
      rw [union_empty,mem_singleton]
      exact (site_kind h).2.2.1
    exact help head h
  inject := by
    intro p hp q hq e
    have hp : p ∈ (program c).jobs := hp
    have hq : q ∈ (program c).jobs := hq
    change label c p = label c q at e
    rw [label,label,dif_pos hp,dif_pos hq] at e
    have := (program c).jobs.equivFin.injective (Fin.ext (Node.share.inj e))
    exact congrArg Subtype.val this
  fresh := by
    rw [disjoint_left]
    intro a h k
    obtain ⟨i,_,h⟩ := mem_biUnion.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have hp : p ∈ (program c).jobs := (mem_filter.mp hp).1
    refine nodes_kind c k ((program c).jobs.equivFin ⟨p,hp⟩) ?_
    change label c p = _
    rw [label,dif_pos hp]

end Compile
end EntGraph
#print axioms EntGraph.Compile.graph_clean
