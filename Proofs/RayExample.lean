import RaySphere
import BendCount

namespace PolyHex.Prescribed.Unnumbered.Bend
open Set Cubical BoundaryQuads

theorem determined : solid = PL.enclosed panels :=
  (sphere.enclosed_eq domain.compact domain.solid (Set.ext fun x => surface.skin x)).symm

theorem ray_example : PL.Sphere panels ∧ RationalSurface panels ∧
    ¬ Convex ℝ (PL.enclosed panels) ∧ reflexCount (PL.enclosed panels) panels = 1 ∧
    ∃ p, ReflexRays (PL.enclosed panels) panels p := by
  rw [← determined]
  exact ⟨sphere,rat,nonconvex,count,(kernel_iff_reflex_rays domain surface).mp
    (one_reflex_kernel domain surface count.le)⟩

end PolyHex.Prescribed.Unnumbered.Bend
