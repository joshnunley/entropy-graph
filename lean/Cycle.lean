import Piece

/-! One directed cycle suffices for every branch to determine all
payloads. An empty tail asks only for already known coordinates. -/
noncomputable section
open Finset
namespace EntGraph
variable {α : Type} [DecidableEq α]

def pack : List (Piece α) → Piece α
  | [] => Piece.nil
  | p :: ps => p.join (pack ps)

def path (A B : Finset α) : List (Piece α) → Jobs α
  | [] => ask B A
  | p :: ps => ask p.data A ∪ path p.data B ps

variable {p : Piece α} {ps : List (Piece α)} {h : Rank α} {A B X : Finset α}

theorem valid_pack : Valid h (pack ps).jobs ↔ ∀ p ∈ ps, Valid h p.jobs := by
  induction ps with
  | nil => simp [pack,Piece.nil,Valid]
  | cons p ps ih => simp [pack,Piece.join,valid_union,ih]

theorem aux_pack (s : ∀ p ∈ ps, h.Gets p.aux (p.data ∪ X)) :
    h.Gets (pack ps).aux ((pack ps).data ∪ X) := by
  induction ps with
  | nil => exact Rank.gets (empty_subset _)
  | cons p ps ih =>
    simp only [pack,Piece.join]
    exact ((s p (by simp)).grow (union_subset_union subset_union_left (Subset.refl _))).pair
      ((ih fun q hq => s q (by simp [hq])).grow
        (union_subset_union subset_union_right (Subset.refl _)))

theorem pass (v : Valid h (path A B ps)) :
    h.Gets (pack ps).data A ∧ h.Gets B A ∧ ∀ q ∈ ps, h.Gets B q.data := by
  induction ps generalizing A with
  | nil =>
    exact ⟨Rank.gets (empty_subset _),valid_ask.mp v,by simp⟩
  | cons p ps ih =>
    obtain ⟨t,u⟩ := valid_union.mp v
    have a := valid_ask.mp t
    obtain ⟨b,c,d⟩ := ih u
    refine ⟨a.pair (b.trans a),c.trans a,?_⟩
    simpa using And.intro c d

theorem circulate (v : Valid h (path p.data p.data ps)) :
    ∀ q ∈ p :: ps, h.Gets (pack (p :: ps)).data q.data := by
  obtain ⟨a,b,c⟩ := pass v
  have f : h.Gets (pack (p :: ps)).data p.data := b.pair a
  exact List.forall_mem_cons.mpr ⟨f,fun q hq => f.trans (c q hq)⟩

end EntGraph
#print axioms EntGraph.valid_pack
#print axioms EntGraph.aux_pack
#print axioms EntGraph.pass
#print axioms EntGraph.circulate
