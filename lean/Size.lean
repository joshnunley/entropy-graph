import Cost
import Program

noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

def Piece.net (p : Piece α) := p.data.card+p.aux.card+p.jobs.card

theorem Piece.net_join (p q : Piece α) : (p.join q).net ≤ p.net+q.net := by
  simp only [net,join]
  have a := card_union_le p.data q.data
  have b := card_union_le p.aux q.aux
  have c := card_union_le p.jobs q.jobs
  omega

theorem path_size (A B : Finset α) (ps : List (Piece α)) :
    (pack ps).net+(path A B ps).card ≤ (ps.map Piece.cost).sum+B.card := by
  induction ps generalizing A with
  | nil => simpa [pack,path,Piece.nil,Piece.net] using ask_size B A
  | cons p ps ih =>
    rw [pack,path,List.map_cons,List.sum_cons]
    have e := (card_union_le _ _).trans (Nat.add_le_add (ask_size p.data A)
      (le_refl (path p.data B ps).card))
    have c : p.cost = p.net+p.data.card := by unfold Piece.cost Piece.net; omega
    have t := p.net_join (pack ps)
    specialize ih p.data
    omega

namespace Program
variable (c : Program α)
def count := (c.rows.map (fun q => q.terms.length)).sum

theorem before : c.nodes.card+c.jobs.card ≤ 2*(c.X.card+1)+(c.allParts.map Piece.cost).sum := by
  have a : c.nodes.card ≤ c.core.aux.card+(c.core.data.card+c.X.card)+1 := by
    unfold nodes
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl (card_union_le _ _))) (card_singleton _).le)
  have b : c.jobs.card ≤ 1+c.X.card+c.core.jobs.card+
      (path c.firstPart.data c.firstPart.data c.later).card := by
    unfold jobs
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ?_ le_rfl)) le_rfl)
    simpa using capacity_size c.X {c.joint} ∅
  have t := path_size c.firstPart.data c.firstPart.data c.later
  have r : c.core.net ≤ c.firstPart.net+(pack c.later).net :=
    c.firstPart.net_join (pack c.later)
  have e : (c.allParts.map Piece.cost).sum =
      c.firstPart.net+c.firstPart.data.card+(c.later.map Piece.cost).sum := by
    change ((c.firstPart :: c.later).map Piece.cost).sum = _
    rw [List.map_cons,List.sum_cons]
    unfold Piece.cost Piece.net
    omega
  unfold Piece.net at r t e
  omega

theorem size {c : Program α} (a : c.Good) :
    c.nodes.card+c.jobs.card ≤
      2*(c.X.card+1)+c.count*c.n*(c.X.card+4*c.n+22)+5*c.rows.length*c.k := by
  have aux (rs : List (Branch α)) (s : ∀ q ∈ rs, q.Good c.X c.n c.k c.N) :
      ((rs.map (fun q => q.piece c.X c.n)).map Piece.cost).sum ≤
      (rs.map (fun q => q.terms.length)).sum*block c.X.card c.n+5*rs.length*c.k := by
    induction rs with
    | nil => simp
    | cons q rs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      exact (Nat.add_le_add (s q (by simp)).cost
        (ih fun t ht => s t (by simp [ht]))).trans (le_of_eq (by ring))
  exact c.before.trans ((Nat.add_le_add le_rfl (aux c.rows a)).trans
    (le_of_eq (by unfold block count; ring)))

end Program
end EntGraph
#print axioms EntGraph.path_size
#print axioms EntGraph.Program.before
#print axioms EntGraph.Program.size
