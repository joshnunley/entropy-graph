import Allocation
import Branch

noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

def Term.worth (h : Rank α) (X : Finset α) (t : Term α) :=
  1-h.cond (t.input X) t.side

inductive Group (h : Rank α) (X : Finset α) (n : ℕ) :
    List (Term α) → List ℝ → Prop
  | nil : Group h X n [] []
  | cons {t : Term α} {ts : List (Term α)} {w v : List ℝ}
      (first : Allocation (t.worth h X) n t.num w)
      (rest : Group h X n ts v) : Group h X n (t :: ts) (w ++ v)

variable {h : Rank α} {X : Finset α} {n k N : ℕ} {q : Branch α}

theorem amounts (cap : h X ≤ 1)
    {ts : List (Term α)} (a : ∀ t ∈ ts, t.Good X n) :
    ∃ ws, Group h X n ts ws ∧ Lengths ws ∧
      ws.sum = 2*n*ts.length+(Rows.minus ts+Rows.mark ts h+Rows.plus ts*(1-h X))/2^n := by
  induction ts with
  | nil => exact ⟨[],.nil,by simp [Lengths],by simp [Rows.minus,Rows.mark,Rows.plus]⟩
  | cons t ts ih =>
    have g := a t (by simp)
    have l := ((h.cap (t.input X) t.side).trans (h.mono g.data)).trans cap
    obtain ⟨w,aw,lw,ew⟩ := achieve (sub_nonneg.mpr l) (sub_le_self _ (h.cpos _ _)) g.2
    obtain ⟨v,av,lv,ev⟩ := ih fun x hx => a _ (by simp [hx])
    refine ⟨w ++ v,.cons aw av,?_,?_⟩
    · intro x r
      exact (List.mem_append.mp r).elim (lw x) (lv x)
    rw [List.sum_append,ew,ev]
    have f := g.1
    by_cases p : t.pos = true <;>
      simp [Rows.minus,Rows.mark,Rows.plus,Term.negative,Term.value,Term.positive,
        Term.input,Term.side,p,Rank.cond,h.zero,sdiff_union_of_subset f] <;> ring

def Plan (h : Rank α) (X : Finset α) (n : ℕ) (q : Branch α) (ws : List ℝ) :=
  Lengths ws ∧ ∃ v, Group h X n q.terms v ∧ ws = v ++ List.replicate q.pad.length 1

theorem Branch.Good.plan (a : q.Good X n k N) (cap : h X ≤ 1) :
    ∃ ws, Plan h X n q ws ∧
      ws.sum = k+(N+q.mark h+Rows.plus q.terms*(1-h X))/2^n := by
  obtain ⟨v,av,lv,ev⟩ := amounts cap a.term
  refine ⟨v ++ List.replicate q.pad.length 1,⟨?_,v,av,rfl⟩,?_⟩
  · intro x r
    rcases List.mem_append.mp r with e | e
    · exact lv x e
    rw [(List.mem_replicate.mp e).2]
    simp
  rw [List.sum_append,ev,a.shift,← a.size]
  simp [Branch.mark,List.sum_replicate]
  ring

end EntGraph
#print axioms EntGraph.amounts
#print axioms EntGraph.Branch.Good.plan
