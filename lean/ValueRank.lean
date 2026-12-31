import Optimum
import RealRank
import Relabel

/-! Polymatroids reach the bound of their family, and no more. -/
noncomputable section
open Finset
namespace EntGraph
open Node

namespace Compile
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} {c : Fin (m+1) → Finset V →₀ ℤ}

/-- A normalized polymatroid on the sites as a rank function on all names. -/
def asRank {k : Table V} (hk : k ∈ unit (polymatroids V)) : Rank (Node V (Fin (m+1))) :=
  Rank.back (f:=Node.site) (Rank.mk k hk.1.1 hk.1.2.1 hk.1.2.2
    fun _ => (hk.1.2.1 (subset_univ _)).trans hk.2.le) fun _ _ h => Node.site.inj h

theorem rank_dense {k : Table V} (hk : k ∈ unit (polymatroids V)) {y : ℝ}
    (hy : ∀ r ∈ rankSizes (program c).nodes (program c).jobs, r ≤ y) (T : ℕ) :
    k ∈ closure (Usable c y (T+1)) := by
  have e (A : Finset V) : asRank (m:=m) hk (sites A) = k A := by
    change k (univ.filter fun v => .site v ∈ sites A) = k A
    congr 1
    ext v
    simp [mem_sites]
  have pos : (0:ℝ) < (T+1:ℕ) := Nat.cast_pos.mpr T.succ_pos
  have u : k ∈ Usable c y (T+1) := by
    refine ⟨T+1,asRank hk,le_rfl,e,((e univ).trans hk.2).le,fun w P lay => ?_⟩
    obtain ⟨r,hr,h⟩ := rank_real pos lay
    exact h.trans (hy r hr)
  exact subset_closure u

theorem rank_bound {R : ℝ} (hR : ∀ k ∈ unit (polymatroids V), ∃ i, whole (c i) k ≤ R)
    (ne : (unit (polymatroids V)).Nonempty) {r : ℝ}
    (hr : r ∈ rankSizes (program c).nodes (program c).jobs) :
    r ≤ Rate (bits c) (cap c) (top c) R := by
  obtain ⟨h,v,rfl⟩ := hr
  refine value_le (fun _ h => h) ne hR v fun p => ?_
  have n := (inv_nonneg.mpr p.le)
  have k : (fun A : Finset V => h (sites A)) ∈ polymatroids V := by
    refine ⟨?_,fun A B e => h.mono (map_subset_map.mpr e),fun A B => ?_⟩
    · change h (sites ∅) = 0
      rw [sites,map_empty,h.zero]
    have := h.sub (sites A) (sites B)
    rwa [sites,sites,← map_union,← map_inter] at this
  have e : (fun A : Finset V => h (sites A) / h (sites univ)) =
      (h (sites univ))⁻¹ • fun A : Finset V => h (sites A) :=
    funext fun A => div_eq_inv_mul _ _
  rw [e]
  exact poly_scale k n

end Compile
end EntGraph
#print axioms EntGraph.Compile.rank_dense
#print axioms EntGraph.Compile.rank_bound
