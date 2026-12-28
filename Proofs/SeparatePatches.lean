import PairPatches
import CoarseSeparation

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical LocalScheme
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q}

def leaf : Fin 6 → Bool := ![false,true,true,true,true,true]
def branch (r : Reading) : Fin 6 → Fan.Slot :=
  ![none,some (slot r 0),some (slot r 3),none,some (slot r 1),some (slot r 2)]

theorem branch_inj : ∀ r i j, leaf i = true → leaf j = true →
    branch r i = branch r j → i = j := by decide

theorem branch_body (p : Plan Q) (i k) (h : leaf k = true) :
    p.piece i (numbering k) =
      p.f.part (p.index i true) (p.mid i) (branch (p.order.reading (i,true)) k) := by
  fin_cases k
  · contradiction
  all_goals rfl

theorem coarse_parent (p : Plan Q) (i k) :
    p.piece i (numbering k) ⊆ p.f.body (p.index i (leaf k)) := by
  cases h : leaf k
  · have e : k = 0 := (by decide : ∀ k, leaf k = false → k = 0) k h
    subst k
    exact Subset.rfl
  · rw [p.branch_body i k h,← (p.f.split (p.index i true) (p.inner i)).1]
    exact subset_iUnion _ _

theorem disjoint (p : Plan Q) (d : Domain K) {i j : Fin (F/2)} {k l}
    (ne : (i,k) ≠ (j,l)) :
    Disjoint (interior (p.piece i (numbering k))) (p.piece j (numbering l)) := by
  by_cases eq : p.index i (leaf k) = p.index j (leaf l)
  · have e : (i,leaf k) = (j,leaf l) := p.order.number.injective eq
    obtain ⟨rfl,matchLeaf⟩ := Prod.mk.inj e
    cases h : leaf l
    · have same : k = l := (by decide : ∀ k l, leaf k = leaf l → leaf l = false → k = l)
        k l matchLeaf h
      exact (ne (by rw [same])).elim
    · have w := matchLeaf.trans h
      rw [p.branch_body i k w,p.branch_body i l h]
      exact p.f.part_disjoint _ (p.inner i) (fun z => ne
        (congrArg (Prod.mk i) (branch_inj _ k l w h z)))
  · exact (p.f.body_disjoint d eq).mono (interior_mono (p.coarse_parent _ _))
      (p.coarse_parent _ _)

theorem separate (D : p.Charts) (d : Domain K) : Separate (patches D) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ ne
  change Disjoint (interior (group D i k).P) (group D j l).P
  rw [carrier D d,carrier D d]
  exact p.disjoint d ne

/-- Once coarse conformity and one consistent labeling are available, the
residual mesh has the stated size and realizes any lateral prescription. -/
theorem residue (D : p.Charts) (d : Domain K)
    (ok : Conforming (patches D)) {Z : TileRule.Relation}
    (lab : ∀ i, ColorChart (patches D i).n (patches D i).points (patches D i).c Z)
    (w : TileRule.Weight) :
    ∃ L : HexFilling (region (patches D)) (Fin (F/2 * 28896)),
      ∀ t : Fin 3 → X, AffineIndependent ℝ t → Tri t ⊆ frontier (region (patches D)) →
        (∃ i j, range t ⊆ range ((patches D i).C.v j)) →
        ¬ Z (t 0) (t 1) → Z (t 1) (t 2) → TileRule.Mixed w L (t 0) (t 1) (t 2) := by
  rw [← expense D]
  exact fill_total (separate D d) ok lab w

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
