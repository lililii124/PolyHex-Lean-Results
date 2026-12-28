import RayTransfer
import BareKernel

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
variable {B : Finset Tuple} {p : X}

theorem Sphere.ray_test (s : Sphere B) :
    ReflexRays (enclosed B) B p ↔ Cone.Visible (enclosed B) p :=
  EdgeProof.reflex_rays_iff s.puncturable.1 s.puncturable.2

theorem Sphere.ray_kernel (s : Sphere B) :
    HasKernel (enclosed B) ↔ ∃ w, ReflexRays (enclosed B) B w :=
  EdgeProof.kernel_iff_reflex_rays s.puncturable.1 s.puncturable.2

theorem Sphere.ray_ball (s : Sphere B) (h : ReflexRays (enclosed B) B p) :
    Extension B ∧ Domain (enclosed B) ∧ Surface (enclosed B) B ∧ Ball (enclosed B) := by
  have k := s.ray_kernel.mpr ⟨p,h⟩
  have e := s.kernel_extension k
  exact ⟨e,s.kernel_domain k,s.puncturable.2,s.extension_ball e⟩

theorem sphere_cubification_rays (s : Sphere B) (h : ReflexRays (enclosed B) B p)
    (even : B.card % 2 = 0) :
    Domain (enclosed B) ∧ Surface (enclosed B) B ∧ Ball (enclosed B) ∧
      (∀ δ, ∃ T, Triangulation (enclosed B) B δ T ∧ T.card = 2 * B.card) ∧
      ∃ C, Mesh (enclosed B) B C ∧ C.card = 16108 * B.card := by
  obtain ⟨_,d,u,e⟩ := s.ray_ball h
  exact ⟨d,u,e,tested_tets d u h,tested_hex d u h even⟩

end PolyHex.Prescribed.Unnumbered.PL
