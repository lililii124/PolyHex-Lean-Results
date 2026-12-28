import FacingIff
import CornerFan

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
open PL.Neighborhood
variable {K : Set X} {B : Finset Tuple} {p : X}

theorem facing_of_global (cl : IsClosed K) (s : Surface K B) (h : HasKernel K) (p : X) :
    FacingPlanes B p := by
  obtain ⟨W,o,⟨z,n⟩,_,see⟩ := h
  obtain ⟨t,b,sub⟩ := Metric.isOpen_iff.mp o z n
  have face {g} (hg : g ∈ B) : body g ⊆ frontier K := fun x hx =>
    (s.skin x).mpr ⟨_,hg,hx⟩
  have full (y) (k : y ∈ K) (w) (a : w ∈ W) : segment ℝ y w ⊆ K := by
    rintro _ ⟨r,u,hr,hu,e,rfl⟩
    rcases hu.eq_or_lt with l|l
    · rw [← l,add_zero] at e
      rwa [← l,e,one_smul,zero_smul,add_zero]
    have m := interior_subset (see w a y k r ⟨hr,by linarith⟩)
    rwa [show 1-r = u by linarith,add_comm] at m
  refine ⟨z-p,?_⟩
  intro v hv i w hw j
  obtain ⟨L,pos,f,g⟩ := split_views (convex_univ) isOpen_univ (mem_univ p)
    (convex_ball z t) Metric.isOpen_ball (Metric.mem_ball_self b)
    (convex_convexHull ℝ _) i (convex_convexHull ℝ _) j (face hw)
    (fun y hy x hx => full y (cl.frontier_subset (face hv hy.1)) x (sub hx))
  exact ⟨L,pos,fun q => f _ (subset_convexHull ℝ _ (mem_range_self q)),
    fun q => g _ (subset_convexHull ℝ _ (mem_range_self q))⟩

theorem fan_iff_planes (d : PL.Puncturable K) (s : Surface K B) (fr : p ∈ frontier K)
    (fan : ReflexFan K B p) : HasKernel K ↔ FacingPlanes B p := by
  refine ⟨fun h => facing_of_global d.compact.isClosed s h p,?_⟩
  intro h
  exact PL.EdgeProof.fan_kernel d s (d.compact.isClosed.frontier_subset fr)
    (h.kernel d.compact.isClosed d.solid s fr) fan

theorem PL.Sphere.fan_iff (s : PL.Sphere B) (hp : ListedPoint B p)
    (fan : ReflexFan (PL.enclosed B) B p) :
    HasKernel (PL.enclosed B) ↔ FacingPlanes B p :=
  fan_iff_planes s.puncturable.1 s.puncturable.2 (hp.skin s.puncturable.2) fan

theorem PL.Sphere.fan_ball (s : PL.Sphere B) (hp : ListedPoint B p)
    (fan : ReflexFan (PL.enclosed B) B p) (h : FacingPlanes B p) :
    PL.Extension B ∧ Domain (PL.enclosed B) ∧ Surface (PL.enclosed B) B ∧
    PL.Ball (PL.enclosed B) := by
  obtain ⟨_,test⟩ := s.ray_kernel.mp ((s.fan_iff hp fan).mpr h)
  exact s.ray_ball test

end PolyHex.Prescribed.Unnumbered
