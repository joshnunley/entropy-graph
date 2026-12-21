import BundleRank

noncomputable section
open Finset
namespace EntGraph.Lift
variable {α : Type} [DecidableEq α]
variable {l : Lift α} {h : Rank α}

theorem Clean.mains (a : l.Clean) (h : Rank α) {i : α} (x : i ∈ l.M) :
    (a.rank h).Gets {i} (l.T i) := by
  have z : i ∉ l.pool := fun f => disjoint_left.mp a.fresh f x
  have e : i ∈ l.full (l.T i) := full_in.mpr ⟨x,Subset.refl _⟩
  have u : (insert i (l.T i) ∩ l.M) ∪ l.full (l.T i) = l.seen (l.T i) := by
    ext y; simp [seen]; grind
  change l.value h ({i} ∪ l.T i) - l.value h (l.T i) = 0
  rw [singleton_union,away h z,u]; ring

theorem Clean.shares (a : l.Clean) (v : Valid h l.old) {p : α × Finset α} (e : p ∈ l.old) :
    (a.rank h).Gets {(l.share p).1} (l.share p).2 := by
  let i := p.1
  let x := l.label p
  let A := (l.T i).erase x ∪ p.2
  obtain ⟨w,b⟩ := a.ground _ e
  have t : x ∈ l.T i := member e
  have z : x ∉ A := by
    have y : x ∉ p.2 := fun f => disjoint_left.mp a.fresh (fill w t) (b f)
    simp [A,y]
  have u : l.T i ⊆ insert x A := by
    intro j f
    by_cases g : j = x
    · exact mem_insert.mpr (Or.inl g)
    exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨g,f⟩))
  have r : p.2 ⊆ l.seen A :=
    (subset_inter (show p.2 ⊆ A from subset_union_right) b).trans subset_union_left
  have d : h.cond {i} (l.seen A) = 0 := (v p e).grow r
  rw [Rank.cond,singleton_union] at d
  change l.value h ({x} ∪ A) - l.value h A = 0
  rw [singleton_union,a.on_share h w t z,if_pos u,d]; ring

theorem Clean.forward (a : l.Clean) (v : Valid h l.old) :
    Valid (a.rank h) l.jobs := by
  apply valid_union.mpr
  constructor
  · intro p hp
    obtain ⟨i,e,rfl⟩ := mem_image.mp hp
    exact a.mains h e
  intro p hp
  obtain ⟨i,e,rfl⟩ := mem_image.mp hp
  exact a.shares v e

theorem exact_shift (a : l.Clean) (r : ℝ) :
    (∃ h : Rank α, Valid h l.jobs ∧ l.old.card - (l.M.card:ℝ) + r ≤ h l.vertices) ↔
    (∃ g : Rank α, Valid g l.old ∧ r ≤ g l.M) := by
  constructor
  · rintro ⟨h,v,w⟩
    obtain ⟨g,u,z⟩ := repair a.toOnGround v
    exact ⟨g,u,by linarith⟩
  rintro ⟨g,u,w⟩
  exact ⟨a.rank g,a.forward u,by rw [a.total]; exact add_le_add le_rfl w⟩

end EntGraph.Lift
#print axioms EntGraph.Lift.Clean.mains
#print axioms EntGraph.Lift.Clean.shares
#print axioms EntGraph.Lift.Clean.forward
#print axioms EntGraph.Lift.exact_shift
