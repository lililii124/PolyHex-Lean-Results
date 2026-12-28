import SeparatePatches
import TriangleSides
namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} (p : Plan Q)

abbrev BatchId (F : ℕ) := Fin (F/2) × Fin 6

def block (u : BatchId F) := p.piece u.1 (numbering u.2)
def root (u : BatchId F) := p.index u.1 (leaf u.2)

theorem parent (u) : p.block u ⊆ p.f.body (p.root u) := p.coarse_parent _ _

theorem parent_slice (u) : IsExtreme ℝ (p.f.body (p.root u))
    (p.block u ∩ frontier (p.f.body (p.root u))) ∨ p.block u = p.f.body (p.root u) := by
  obtain ⟨i,k⟩ := u
  unfold block root
  dsimp only
  cases h : leaf k
  · have e : k = 0 := (by decide : ∀ k, leaf k = false → k = 0) k h
    subst k
    exact Or.inr rfl
  · left
    rw [p.branch_body _ _ h,(p.f.split (p.index i true) (p.inner i)).2.1]
    exact (p.f.facet _ _).1.2.2.2

theorem block_meet (d : Domain K) (u v : BatchId F) :
    IsExtreme ℝ (p.block u) (p.block u ∩ p.block v) := by
  by_cases eq : p.root u = p.root v
  · obtain ⟨i,k⟩ := u
    obtain ⟨j,l⟩ := v
    have e : (i,leaf k) = (j,leaf l) := p.order.number.injective eq
    obtain ⟨rfl,m⟩ := Prod.mk.inj e
    change IsExtreme ℝ (p.piece i (numbering k))
      (p.piece i (numbering k) ∩ p.piece i (numbering l))
    cases h : leaf l
    · have same := (by decide : ∀ k l, leaf k = leaf l → leaf l = false → k = l)
        k l m h
      rw [same,inter_self]
    · rw [p.branch_body _ _ (m.trans h),p.branch_body _ _ h]
      exact p.f.part_meet _ (p.inner i) _ _
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz hxy
  have sx := p.parent u hx
  have sy := p.parent u hy
  have sz := p.parent u hz.1
  have tz := p.parent v hz.2
  have pair := (p.f.body_meet d (p.root u) (p.root v)).2 sx sy ⟨sz,tz⟩ hxy
  have tx := pair.1.2
  have ty := pair.2.2
  rcases p.parent_slice v with cut|same
  · have wall : z ∈ frontier (p.f.body (p.root v)) :=
      ⟨subset_closure tz,fun hi => disjoint_left.mp (p.f.body_disjoint d (Ne.symm eq)) hi sz⟩
    have both := cut.2 tx ty ⟨hz.2,wall⟩ hxy
    exact ⟨⟨hx,both.1.1⟩,⟨hy,both.2.1⟩⟩
  · exact ⟨⟨hx,same.symm.subset tx⟩,⟨hy,same.symm.subset ty⟩⟩

def owner (i : Fin (F/2)) (b : Bool) : BatchId F := (i,if b then 3 else 0)

theorem base_owner (d : Domain K) (i b) (u : BatchId F)
    (inc : (Q.quad (p.index i b)).body ⊆ p.block u) : u = owner i b := by
  have sub : (Q.quad (p.index i b)).body ⊆ (Q.quad (p.root u)).body := by
    rw [← (p.f.total d).2.1 (p.root u)]
    exact subset_inter (inc.trans (p.parent u)) (fun x hx => (Q.skin x).mpr ⟨_,hx⟩)
  have rev := Q.meet (p.root u) (p.index i b)
  rw [inter_eq_self_of_subset_right sub] at rev
  have e : p.root u = p.index i b := (Q.unique (Quad.rigid rev)).symm
  obtain ⟨j,k⟩ := u
  have m : (j,leaf k) = (i,b) := p.order.number.injective e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj m
  cases h : leaf k
  · have z : k = 0 := (by decide : ∀ k, leaf k = false → k = 0) k h
    subst k
    rfl
  · rw [h] at inc
    change (Q.quad (p.index j true)).body ⊆ p.piece j (numbering k) at inc
    rw [p.branch_body _ _ h] at inc
    let a := p.index j true
    let r := p.order.reading (j,true)
    have tile : p.f.tile a none ⊆ p.f.tile a (branch r k) := by
      rw [← (p.f.split a (p.inner j)).2.1 (branch r k)]
      refine subset_inter inc ?_
      rw [← p.f.skin]
      exact subset_iUnion _ _
    have equal := p.f.tile_inj a ((p.f.facet a none).2 _ (p.f.facet _ _).1 tile)
    have z : k = 3 := branch_inj r k 3 h rfl equal.symm
    subst k
    rfl

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
