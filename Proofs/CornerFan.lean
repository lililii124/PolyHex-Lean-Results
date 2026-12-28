import RaySphere
import Trivalent
import PunctureCriterion

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
open PL.Neighborhood
variable {K : Set X} {B : Finset Tuple} {p : X}

theorem PL.Neighborhood.ListedPoint.skin (hp : ListedPoint B p) (s : Surface K B) :
    p ∈ frontier K := by
  obtain ⟨v,b,i,rfl⟩ := hp
  exact (s.skin _).mpr ⟨v,b,subset_convexHull ℝ _ (mem_range_self i)⟩

theorem PL.Neighborhood.ListedPoint.local_view (hp : ListedPoint B p)
    (d : PL.Puncturable K) (s : Surface K B)
    (h : (adjacent B p).ncard ≤ 3 ∨ CornerCone B p) : LocalKernel K p := by
  have c := h.elim (fun a => TrivalentAt.cone ⟨adjacent_finite _ _,a⟩ hp s) id
  exact c.kernel d s (hp.skin s)

theorem corner_fan_bounds (d : Domain K) (s : Surface K B) (hp : ListedPoint B p)
    (h : (adjacent B p).ncard ≤ 3 ∨ CornerCone B p)
    (fan : ReflexFan K B p) :
    (∀ δ, ∃ T, Triangulation K B δ T ∧ T.card = 2 * B.card) ∧
      (B.card % 2 = 0 → ∃ C, Mesh K B C ∧ C.card = 16108 * B.card) :=
  fan_bound d s (d.compact.isClosed.frontier_subset (hp.skin s))
    (hp.local_view (PL.puncturable_of_domain d) s h) fan

theorem PL.Sphere.corner_fan (s : PL.Sphere B) (hp : ListedPoint B p)
    (h : (adjacent B p).ncard ≤ 3 ∨ CornerCone B p)
    (fan : ReflexFan (PL.enclosed B) B p) : HasKernel (PL.enclosed B) := by
  obtain ⟨d,u⟩ := s.puncturable
  exact PL.EdgeProof.fan_kernel d u (d.compact.isClosed.frontier_subset (hp.skin u))
    (hp.local_view d u h) fan

theorem PL.sphere_cubification_fan (s : PL.Sphere B) (hp : ListedPoint B p)
    (h : (adjacent B p).ncard ≤ 3 ∨ CornerCone B p)
    (fan : ReflexFan (PL.enclosed B) B p) (even : B.card % 2 = 0) :
    ∃ K, Domain K ∧ Surface K B ∧ PL.Ball K ∧ ∃ C, Mesh K B C ∧ C.card = 16108 * B.card := by
  obtain ⟨_,m⟩ := s.ray_kernel.mp (s.corner_fan hp h fan)
  obtain ⟨d,t,b,_,q⟩ := PL.sphere_cubification_rays s m even
  exact ⟨_,d,t,b,q⟩

end PolyHex.Prescribed.Unnumbered
