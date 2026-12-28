import ImageFrontier
import BallReduction

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

theorem cube_chart_iff :
    BoundByCube B ↔ ∃ K, Ball K ∧ frontier K = carrier B := by
  constructor
  · rintro ⟨f,cf,i,a,e⟩
    exact ⟨_,LocalImage.from_injection CubeExample.domain a cf i,
      (LocalImage.injection_frontier CubeExample.domain a cf i).symm.trans e⟩
  rintro ⟨K,h,e⟩
  have d := h.domain
  obtain ⟨f,g,cf,cg,ff,gg,inv,p,q⟩ := h
  exact ⟨f,cf,inv.1.injOn,p,(LocalImage.boundary CubeExample.domain.compact.isClosed
    d.compact.isClosed cf cg ff gg inv p q).trans e⟩

theorem chart_of_extension (h : Extension B) : BoundByCube B := by
  obtain ⟨f,e,p,_⟩ := h
  exact ⟨f,f.continuous.continuousOn,f.injective.injOn,p,e⟩

theorem sphere_chart_iff (s : Sphere B) (even : B.card % 2 = 0) :
    (∃ K, Domain K ∧ Surface K B ∧ Ball K ∧ ∃ C, Mesh K B C) ↔ BoundByCube B :=
  (boundary_iff s even).trans cube_chart_iff.symm

theorem chart_target_iff : EmbeddedTarget ↔
    ∀ B, Sphere B → B.card % 2 = 0 → BoundByCube B :=
  ⟨fun h B s e => (sphere_chart_iff s e).mp (h B s e),
    fun h B s e => (sphere_chart_iff s e).mpr (h B s e)⟩

theorem chart_example : ∃ B, Sphere B ∧ B.card = 6 ∧ BoundByCube B := by
  obtain ⟨B,s,h,⟨z,r⟩⟩ := Star.example_skin
  exact ⟨B,s,h,chart_of_extension (Star.extension s r)⟩

end PolyHex.Prescribed.Unnumbered.PL
