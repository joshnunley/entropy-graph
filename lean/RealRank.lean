import RealCode
import Helpers

/-! Polymatroids that reach the storage bound of a layout. A payload has the
length of its part of the string, and helpers are principal extensions. -/
noncomputable section
open Finset
namespace EntGraph
open Node

/-- Base ranks plus the normalized length of the union of the payload intervals. -/
def mixed {α : Type} [DecidableEq α] (g : Rank α) (X T : Finset α) (d : Disjoint X T) {t w : ℕ}
    (pos : (0:ℝ) < t) (P : α → Finset (Fin w)) (small : ∀ a, (P a).card ≤ t) : Rank α where
  val C := g (C ∩ X) + (((C ∩ T).biUnion P).card : ℝ) / t
  zero := by simp [g.zero]
  mono := fun C D h => add_le_add (g.mono (inter_subset_inter_right h))
    (div_le_div_of_nonneg_right (by
      exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left _
        (inter_subset_inter_right h))) pos.le)
  sub C D := by
    have a := g.sub (C ∩ X) (D ∩ X)
    rw [← union_inter_distrib_right,← inter_inter_distrib_right] at a
    have b := card_union_add_card_inter ((C ∩ T).biUnion P) ((D ∩ T).biUnion P)
    rw [← union_biUnion,← union_inter_distrib_right] at b
    have e : ((C ∩ D ∩ T).biUnion P).card ≤
        ((C ∩ T).biUnion P ∩ (D ∩ T).biUnion P).card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
      simp only [mem_inter] at hv
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨v,mem_inter.mpr ⟨hv.1.1,hv.2⟩,hx⟩,
        mem_biUnion.mpr ⟨v,mem_inter.mpr ⟨hv.1.2,hv.2⟩,hx⟩⟩
    have k : ((((C ∪ D) ∩ T).biUnion P).card : ℝ) + ((C ∩ D ∩ T).biUnion P).card ≤
        ((C ∩ T).biUnion P).card + ((D ∩ T).biUnion P).card := by
      rw [← Nat.cast_add,← Nat.cast_add]
      exact_mod_cast (Nat.add_le_add_left e _).trans b.le
    have := div_le_div_of_nonneg_right k pos.le
    rw [add_div,add_div] at this
    linarith
  unit i := by
    by_cases h : i ∈ X
    · rw [singleton_inter_of_mem h,singleton_inter_of_notMem (disjoint_left.mp d h)]
      simpa using g.unit i
    rw [singleton_inter_of_notMem h,g.zero,zero_add,div_le_one pos]
    refine le_trans ?_ (Nat.cast_le.mpr (small i))
    exact_mod_cast card_le_card (biUnion_subset.mpr fun a ha => by
      rw [mem_singleton.mp (mem_inter.mp ha).1])

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} {c : Fin (m+1) → Finset V →₀ ℤ}
  {t w : ℕ}

theorem rank_real {g : Rank (Node V (Fin (m+1)))} (pos : (0:ℝ) < t)
    {P : Node V (Fin (m+1)) → Finset (Fin w)} (lay : Layout c g t w P) :
    ∃ r ∈ rankSizes (program c).nodes (program c).jobs, g (sites univ) + (w:ℝ)/t ≤ r := by
  have d : Disjoint (sites univ) (program c).core.data := (data_sites (Subset.refl _)).symm
  let h := mixed g (sites univ) (program c).core.data d pos P lay.small
  have hv (C) : h C = g (C ∩ sites univ) +
      (((C ∩ (program c).core.data).biUnion P).card : ℝ) / t := rfl
  have eb {C : Finset (Node V (Fin (m+1)))} (e : C ⊆ sites univ) : h C = g C := by
    rw [hv,inter_eq_left.mpr e,disjoint_iff_inter_eq_empty.mp (d.mono_left e)]
    simp
  let cs : List (Supply (Node V (Fin (m+1)))) :=
    (loads c).map fun l => ⟨l.pay ∪ l.base,l.side,l.help⟩
  obtain ⟨f,old,ok⟩ := Supply.install (X:=ground c) (h:=h) cs
    (List.pairwise_map.mpr (loads_apart c)) (by
      intro s hs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
      obtain ⟨a1,a2,a3,_,_,_⟩ := loads_inside c l hl
      obtain ⟨f1,f2⟩ := loads_fresh l hl
      refine ⟨f2,f1,?_⟩
      have pd := lay.paid l hl
      have e1 : (l.pay ∪ l.base ∪ l.side) ∩ sites univ = l.base ∪ l.side := by
        rw [union_assoc,union_inter_distrib_right,inter_eq_left.mpr (union_subset a2 a3),
          disjoint_iff_inter_eq_empty.mp (data_sites a1),empty_union]
      have e2 : (l.pay ∪ l.base ∪ l.side) ∩ (program c).core.data = l.pay := by
        rw [union_assoc,union_inter_distrib_right,inter_eq_left.mpr a1,
          disjoint_iff_inter_eq_empty.mp (d.mono_left (union_subset a2 a3)),union_empty]
      change h (l.pay ∪ l.base ∪ l.side) - h l.side ≤ _
      rw [eb a3,hv,e1,e2]
      rw [Rank.cond] at pd
      have : (((l.pay.biUnion P).card : ℝ)) / t ≤ l.help.card - (g (l.base ∪ l.side) - g l.side) := by
        rw [div_le_iff₀ pos]
        linarith
      linarith)
  have whole (i) : (rowPiece c i).data.biUnion P = univ := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨a,ha,k⟩ := lay.full i x
    exact mem_biUnion.mpr ⟨a,ha,k⟩
  have span {C : Finset (Node V (Fin (m+1)))} {i} (e : (rowPiece c i).data ⊆ C) :
      h C = g (C ∩ sites univ) + (w:ℝ)/t := by
    have : (C ∩ (program c).core.data).biUnion P = univ := by
      refine univ_subset_iff.mp ((whole i).symm.subset.trans
        (biUnion_subset_biUnion_of_subset_left _ (subset_inter e (row_data c i))))
    rw [hv,this,card_univ,Fintype.card_fin]
  refine ⟨f (program c).nodes,⟨f,?_,rfl⟩,?_⟩
  · intro q hq
    rcases program_jobs c hq with ⟨l,hl,k⟩ | ⟨i,j,h1,h2,_⟩
    · exact ok ⟨l.pay ∪ l.base,l.side,l.help⟩ (List.mem_map.mpr ⟨l,hl,rfl⟩) q k
    have m := row_data c j h2
    have s1 := (row_data c i).trans (subset_union_left (s₂:=sites univ))
    have s2 : {q.1} ∪ (rowPiece c i).data ⊆ ground c :=
      union_subset (singleton_subset_iff.mpr (mem_union_left _ m)) s1
    unfold Rank.Gets Rank.cond
    rw [h1,old _ s2,old _ s1,span subset_union_right,span (Subset.refl _),
      union_inter_distrib_right,singleton_inter_of_notMem
        (disjoint_left.mp (data_sites (Subset.refl _)) m),empty_union,sub_self]
  refine le_trans (le_of_eq ?_) (f.mono (union_subset (nodes_sites c)
    ((row_data c 0).trans (nodes_data c))))
  rw [old _ (union_subset subset_union_right ((row_data c 0).trans subset_union_left)),
    span (i:=0) subset_union_right]
  congr 2
  rw [union_inter_distrib_right,inter_self,
    disjoint_iff_inter_eq_empty.mp (data_sites (row_data c 0)),union_empty]

end Compile
end EntGraph
#print axioms EntGraph.Compile.rank_real
