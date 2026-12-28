import RegionFilling
import EnclosureBall
import BareColor

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
variable {B : Finset Tuple}

/-- This filling is derived before determining the PL type of the
enclosed region. The prescribed geometric surface is unchanged. -/
theorem Sphere.enclosed_mesh (s : Sphere B) (even : B.card % 2 = 0) :
    ∃ C, Mesh (enclosed B) B C ∧ C.card ≤ (385568 * (16385 * 4096)) * B.card^3 ∧
      (RationalSurface B → RationalMesh C) := by
  obtain ⟨d,h⟩ := s.puncturable
  exact d.bounded h (d.from_color h even s.color)

theorem Sphere.enclosed_mesh_iff (s : Sphere B) :
    (∃ C, Mesh (enclosed B) B C) ↔ B.card % 2 = 0 := by
  obtain ⟨d,h⟩ := s.puncturable
  exact (d.mesh_iff h).trans ⟨fun k => k.1,fun e => d.from_color h e s.color⟩

theorem sphere_mesh_from_boundary (s : Sphere B) (even : B.card % 2 = 0) :
    ∃ K, IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧
      (∀ T : Set X, T.Finite → IsPreconnected (K \ T)) ∧ Surface K B ∧
      ∃ C, Mesh K B C ∧ C.card ≤ (385568 * (16385 * 4096)) * B.card^3 ∧
        (RationalSurface B → RationalMesh C) := by
  obtain ⟨d,h⟩ := s.puncturable
  exact ⟨_,d.compact,d.connected,d.solid,d.remove_finite,h,s.enclosed_mesh even⟩

theorem embedded_example :
    ∃ B, Sphere B ∧ B.card = 6 ∧ Puncturable (enclosed B) ∧ Ball (enclosed B) ∧
      ∃ C, Mesh (enclosed B) B C := by
  obtain ⟨B,s,h,⟨z,r⟩⟩ := Star.example_skin
  have even : B.card % 2 = 0 := by norm_num [h]
  have chart := Star.extension s r
  obtain ⟨K,d,t,b,m⟩ := from_extension s chart even
  exact ⟨B,s,h,s.puncturable.1,(s.ball_iff even).mp ⟨K,d,t,b,m⟩,s.enclosed_mesh_iff.mpr even⟩

end PolyHex.Prescribed.Unnumbered.PL
