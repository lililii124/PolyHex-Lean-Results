import ShadowWalls

namespace PolyHex.Prescribed.Unnumbered.PL.Winding
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

namespace Apex
variable (p : Apex Q)

theorem tile_closed (i) : IsClosed (p.tile i) := by
  rcases i with ⟨f,(_|j)⟩
  · exact (finite_range (Q.quad f).v).isCompact_convexHull.isClosed
  · change IsClosed (convexHull ℝ (insert p.a
      (segment ℝ ((Q.quad f).v j) ((Q.quad f).v (j+1)))))
    rw [← convexHull_pair,PyramidFaces.insert_hull]
    exact (((finite_singleton _).insert _).insert _).isCompact_convexHull.isClosed

theorem outer (f j) : p.tile (f,j) ⊆ frontier (p.cell f) := by
  have ex : IsExtreme ℝ (p.cell f) (p.tile (f,j)) := by
    cases j with
    | none => exact (Q.quad f).peak_extreme (p.full f)
    | some i => exact (Q.quad f).peak_lateral (p.full f) (convex_segment _ _) ((Q.quad f).sides i)
  intro x hx
  refine ⟨subset_closure (ex.1 hx),?_⟩
  intro interior
  have eq := FacetGeometry.extreme_interior ex interior hx
  obtain ⟨L,b,nz,onPlane,_⟩ := separators (Q.quad f) p.a (p.full f) j
  obtain ⟨y,hy,off⟩ := (PlaneCut.off_dense nz b).exists_mem_open isOpen_interior (p.full f)
  exact hy (onPlane _ (eq.symm.subset (interior_subset off)))

theorem skin (f) {x} (hx : x ∈ frontier (p.cell f)) : ∃ j, x ∈ p.tile (f,j) := by
  have cv : Convex ℝ (p.cell f) := convex_convexHull ℝ _
  have d := p.domain f
  have xc := d.compact.isClosed.frontier_subset hx
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point cv.interior isOpen_interior hx.2
  have weak : p.cell f ⊆ {z | L z ≤ L x} :=
    d.solid.symm.subset.trans (closure_minimal (fun z hz => (hL z hz).le)
      (isClosed_le L.continuous continuous_const))
  have ex : IsExposed ℝ (p.cell f) (L.toExposed (p.cell f)) :=
    ContinuousLinearMap.toExposed.isExposed
  have hit : x ∈ L.toExposed (p.cell f) := ⟨xc,fun _ h => weak h⟩
  have ne : L.toExposed (p.cell f) ≠ p.cell f := by
    intro eq
    obtain ⟨y,hy⟩ := p.full f
    have ym := eq.symm.subset (interior_subset hy)
    exact (hL y hy).not_le (ym.2 x xc)
  obtain ⟨j,sub⟩ := cover_face (Q.quad f) p.a (S := L.toExposed (p.cell f))
    ⟨⟨x,hit⟩,ne,ex.convex cv,ex.isExtreme⟩
  exact ⟨j,sub hit⟩

theorem base_unique (f : Fin F) {x} (h : x ∈ (Q.quad f).body)
    (free : ∀ j, x ∉ p.tile (f,some j)) {g} (hit : x ∈ (Q.quad g).body) : g = f := by
  by_contra ne
  have miss : ¬ (Q.quad f).body ⊆ (Q.quad f).body ∩ (Q.quad g).body :=
    fun sub => ne (Q.diag_unique (fun _ => false) f g (sub (Q.diag_body _ f)).2)
  obtain ⟨j,e⟩ := (Q.quad f).extreme_in_side ((Q.quad f).convex.inter (Q.quad g).convex)
    (Q.meet f g) miss
  exact free j (peak_base _ _ (e ⟨h,hit⟩))

end Apex

end PolyHex.Prescribed.Unnumbered.PL.Winding
