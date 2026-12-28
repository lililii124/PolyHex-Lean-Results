import CommonApex

namespace PolyHex.Prescribed.Unnumbered.Pairing.Fan
open Set Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} (p : Fan Q)
abbrev Slot := Option (Fin 4)

def tile (i : Fin F) : Slot → Set X
  | none => (Q.quad i).body
  | some j => p.side i j

theorem facet (i : Fin F) (j : Slot) : Facet (p.body i) (p.tile i j) := by
  rw [p.facet_iff]
  cases j with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ⟨j,rfl⟩

theorem skin (i) : (⋃ j, p.tile i j) = frontier (p.body i) := by
  apply Subset.antisymm
  · apply iUnion_subset
    intro j x hx
    have e := (p.facet i j).1
    exact ⟨subset_closure (e.2.2.2.1 hx),
      fun hi => e.2.1 (FacetGeometry.extreme_interior e.2.2.2 hi hx)⟩
  intro x hx
  have cl := (p.compact i).isClosed
  have xc := cl.frontier_subset hx
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point (p.cv i).interior isOpen_interior hx.2
  have weak : p.body i ⊆ {z | L z ≤ L x} :=
    (Residue.regular_convex cl (p.cv i) (p.full i)).symm.subset.trans
      (closure_minimal (fun z hz => (hL z hz).le) (isClosed_le L.continuous continuous_const))
  have ex : IsExposed ℝ (p.body i) (L.toExposed (p.body i)) :=
    ContinuousLinearMap.toExposed.isExposed
  have hit : x ∈ L.toExposed (p.body i) := ⟨xc,fun _ h => weak h⟩
  have ne : L.toExposed (p.body i) ≠ p.body i := by
    intro eq
    obtain ⟨y,hy⟩ := p.full i
    have ym := eq.symm.subset (interior_subset hy)
    exact (hL y hy).not_le (ym.2 x xc)
  have pr : ProperFace (p.body i) (L.toExposed (p.body i)) :=
    ⟨⟨x,hit⟩,ne,ex.convex (p.cv i),ex.isExtreme⟩
  apply mem_iUnion.mpr
  rcases (p.local_peak i).proper_cases (mem_singleton i) pr with sub|⟨j,h⟩
  · exact ⟨none,sub hit⟩
  · exact ⟨some j,by rw [tile,p.as_side];exact h hit⟩

theorem tile_closed (i j) : IsClosed (p.tile i j) := by
  cases j with
  | none => exact (finite_range (Q.quad i).v).isCompact_convexHull.isClosed
  | some j =>
    rw [tile,← p.triangle]
    exact (finite_range _).isCompact_convexHull.isClosed

theorem visible_inside (i) {s} (hs : s ∈ interior (p.body i)) :
    Cone.Visible (p.body i) s := by
  intro y hy t ht
  rcases ht.1.eq_or_lt with eq|pos
  · rw [← eq,sub_zero,one_smul,zero_smul,add_zero]
    exact hs
  · exact (p.cv i).openSegment_interior_self_subset_interior hs hy
      ⟨1-t,t,sub_pos.mpr ht.2,pos,sub_add_cancel _ _,rfl⟩

def part (i : Fin F) (s : X) (k : Slot) := peak s (p.tile i k)

def four (i : Fin F) (s : X) (j : Fin 4) : Fin 4 → X :=
  Fin.cons s (![p.z,(Q.quad i).v j,(Q.quad i).v (j+1)] : Fin 3 → X)

theorem four_body (i s j) : Tet (p.four i s j) = p.part i s (some j) := by
  rw [four,PyramidFaces.tet_eq,part,tile,← p.triangle]
  rfl

theorem four_independent (i) {s} (hs : s ∈ interior (p.body i)) (j) :
    AffineIndependent ℝ (p.four i s j) := by
  refine ConeSimplex.affine_cons (p.compact i).isClosed (interior_subset hs)
    (p.visible_inside i hs) ((p.local_peak i).side_independent (mem_singleton i) j) ?_
  rw [← p.skin]
  apply Subset.trans _ (subset_iUnion (p.tile i) (some j))
  exact (p.triangle i j).subset

theorem split (i) {s} (hs : s ∈ interior (p.body i)) :
    (⋃ k, p.part i s k) = p.body i ∧
    (∀ k, p.part i s k ∩ frontier (p.body i) = p.tile i k) ∧
    (∀ j k, p.part i s j ∩ p.part i s k = peak s (p.tile i j ∩ p.tile i k)) ∧
    ∀ j, AffineIndependent ℝ (p.four i s j) ∧ Tet (p.four i s j) = p.part i s (some j) := by
  obtain ⟨cov,_,tr,eq⟩ := Cone.convex_coning (p.tile i) (p.compact i).isClosed
    (p.compact i).isBounded (interior_subset hs) (p.visible_inside i hs) (p.skin i)
    (p.tile_closed i) (fun j => (p.facet i j).1.2.2.1)
  exact ⟨cov,tr,eq,fun j => ⟨p.four_independent i hs j,p.four_body i s j⟩⟩

end PolyHex.Prescribed.Unnumbered.Pairing.Fan
