import BoundaryTools
import GaugeRescale

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem convex_domain (compact : IsCompact K) (cv : Convex ℝ K)
    (full : (interior K).Nonempty) : Domain K := by
  have closed := compact.isClosed
  obtain ⟨o,ho⟩ := full
  refine ⟨compact,cv.isConnected ⟨o,interior_subset ho⟩,?_,?_⟩
  · apply Subset.antisymm (closure_minimal interior_subset closed)
    intro x hx
    exact closure_mono (cv.openSegment_interior_closure_subset_interior ho (subset_closure hx))
      (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))
  obtain ⟨a,_,ha,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall cv
    ⟨o,ho⟩ compact.isBounded
  obtain ⟨b,_,hb,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    CubeExample.cube_convex ⟨_,CubeExample.center_interior⟩ CubeExample.domain.compact.isBounded
  rw [closed.closure_eq] at ha
  rw [CubeExample.domain.compact.isClosed.closure_eq] at hb
  let e := a.trans b.symm
  have eq (x : X) : x ∈ K ↔ e x ∈ CubeExample.cube := by
    rw [← a.injective.mem_set_image,ha,← hb]
    exact ⟨fun ⟨y,hy,h⟩ => by
      change b.symm (a x) ∈ _
      rw [← h,b.symm_apply_apply]
      exact hy,fun h => ⟨e x,h,b.apply_symm_apply _⟩⟩
  intro x hx
  obtain ⟨U,V,u,v,hit,⟨chart⟩⟩ := CubeExample.cube_manifold (e x) ((eq x).mp hx)
  refine ⟨e ⁻¹' U,V,u.preimage e.continuous,v,hit,⟨Homeomorph.trans ?_ chart⟩⟩
  exact e.subtype (fun z => and_congr_right fun _ => eq z)
end PolyHex.Prescribed.Unnumbered
