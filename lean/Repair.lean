import Envelope
import Request

noncomputable section
open Finset
namespace EntGraph.Envelope
variable {α : Type} [DecidableEq α]
variable (h : Rank α) (d : α → ℝ) (M : Finset α)

theorem add {i : α} {A : Finset α} {r : ℝ} (a : A ⊆ M) (p : 0 ≤ r)
    (b : i ∈ M → h.cond {i} A ≤ d i + r) :
    val h d M ({i} ∪ A) - val h d M A ≤ r := by
  obtain ⟨s,x,_⟩ := spec h d M A
  rw [inter_eq_left.mpr a] at x
  let S := pick h d M A
  by_cases y : i ∈ M ∧ i ∉ S
  · have z := (spec h d M ({i} ∪ A)).2.2 _ (insert_subset y.1 s)
      (inter_subset_left.trans (by rw [singleton_union]; exact insert_subset_insert i x))
    have u := (h.more {i} A S x).trans (b y.1)
    rw [Rank.cond,singleton_union] at u
    change val h d M ({i} ∪ A) ≤ cost h d (insert i S) at z
    change val h d M ({i} ∪ A) - cost h d S ≤ r
    unfold cost at z ⊢
    rw [sum_insert y.2] at z
    linarith
  have t : ({i} ∪ A) ∩ M ⊆ S := by
    intro j u
    obtain ⟨v,w⟩ := mem_inter.mp u
    rcases mem_union.mp v with k | k
    · obtain rfl := mem_singleton.mp k
      exact by_contra fun n => y ⟨w,n⟩
    exact x k
  exact (sub_nonpos.mpr ((spec h d M _).2.2 S s t)).trans p

def fix (nonneg : ∀ i ∈ M, 0 ≤ d i) : Rank α where
  val A := val h d M A-val h d M ∅
  zero := sub_self _
  mono := fun _ _ u => sub_le_sub ((increasing h d M) u) le_rfl
  sub A B := by linarith [sub h d M A B]
  unit i := by
    have w := add h d M (i:=i) (empty_subset M) (show (0:ℝ) ≤ 1 by simp)
      (fun y => (h.cap {i} ∅).trans ((h.unit i).trans (le_add_of_nonneg_left (nonneg i y))))
    simpa using w

variable (nonneg : ∀ i ∈ M, 0 ≤ d i)
theorem recovers {i : α} {B : Finset α} (b : B ⊆ M) (q : h.cond {i} B ≤ d i) :
    (fix h d M nonneg).Gets {i} B := by
  have t := add h d M (i:=i) b le_rfl (fun _ => q.trans_eq (add_zero _).symm)
  refine le_antisymm ?_ ((fix h d M nonneg).cpos _ _)
  simp only [Rank.cond,fix]
  linarith

theorem total : cost h d M ≤ fix h d M nonneg M := by
  obtain ⟨s,t,_⟩ := spec h d M M
  rw [inter_self] at t
  have p := (spec h d M ∅).2.2 _ (empty_subset M) inter_subset_left
  simp only [cost,h.zero,sum_empty,sub_zero] at p
  change cost h d M ≤ cost h d (pick h d M M)-val h d M ∅
  rw [Subset.antisymm s t]
  linarith

end EntGraph.Envelope
#print axioms EntGraph.Envelope.add
#print axioms EntGraph.Envelope.fix
#print axioms EntGraph.Envelope.recovers
#print axioms EntGraph.Envelope.total
