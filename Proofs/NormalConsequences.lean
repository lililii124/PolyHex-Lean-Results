import FourNormals
import RaySphere

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {L : Tuple → X →ₗ[ℝ] ℝ} {z : X}

theorem NormalList.rays (g : NormalList K B L) (d : PL.Puncturable K) (s : Surface K B) :
    ReflexRays K B z ↔ ∀ v ∈ B, L v z < L v (v 0) :=
  (PL.EdgeProof.reflex_rays_iff d s).trans
    ((g.visible ⟨d.compact,d.solid⟩ s).trans room_iff)

theorem four_side_bound (d : Domain K) (s : Surface K B)
    (g : NormalList K B L) (h : FourSides B L) :
    (∀ δ, ∃ T, Triangulation K B δ T ∧ T.card = 2 * B.card) ∧
      (B.card % 2 = 0 → ∃ C, Mesh K B C ∧ C.card = 16108 * B.card) := by
  have k := (g.four ⟨d.compact,d.solid⟩ d.connected.nonempty s).mpr h
  exact ⟨kernel_tets d s k,strict_kernel_count d s k⟩

theorem PL.Sphere.has_normals (s : PL.Sphere B) :
    ∃ M, NormalList (PL.enclosed B) B M := by
  obtain ⟨d,t⟩ := s.puncturable
  exact normal_list ⟨d.compact,d.solid⟩ t

theorem PL.Sphere.four (s : PL.Sphere B) (g : NormalList (PL.enclosed B) B L) :
    HasKernel (PL.enclosed B) ↔ FourSides B L := by
  obtain ⟨d,t⟩ := s.puncturable
  exact g.four ⟨d.compact,d.solid⟩ d.connected.nonempty t

theorem PL.sphere_cubification_four (s : PL.Sphere B) (g : NormalList (PL.enclosed B) B L)
    (h : FourSides B L) (e : B.card % 2 = 0) :
    ∃ K, Domain K ∧ Surface K B ∧ PL.Ball K ∧
      ∃ C, Mesh K B C ∧ C.card = 16108 * B.card := by
  obtain ⟨w,r⟩ := s.ray_kernel.mp ((s.four g).mpr h)
  obtain ⟨d,t,b,_,m⟩ := PL.sphere_cubification_rays s r e
  exact ⟨_,d,t,b,m⟩

end PolyHex.Prescribed.Unnumbered
