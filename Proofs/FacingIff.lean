import FacingKernel
import SplitViews
import Trivalent

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p : X}

theorem facing_of_kernel (cl : IsClosed K) (s : Surface K B) (h : LocalKernel K p) :
    FacingPlanes B p := by
  obtain ⟨U,W,o,m,u,n,see⟩ := h
  obtain ⟨r,a,inc⟩ := Metric.isOpen_iff.mp o p m
  obtain ⟨z,k⟩ := Nonempty.of_closure (show (closure W).Nonempty from ⟨p,n⟩)
  obtain ⟨t,b,sub⟩ := Metric.isOpen_iff.mp u z k
  refine ⟨z-p,?_⟩
  intro v hv i w hw j
  have face {g} (hg : g ∈ B) : body g ⊆ frontier K := fun x hx =>
    (s.skin x).mpr ⟨_,hg,hx⟩
  obtain ⟨L,pos,f,g⟩ := split_views (convex_ball p r) Metric.isOpen_ball
    (Metric.mem_ball_self a) (convex_ball z t) Metric.isOpen_ball
    (Metric.mem_ball_self b) (convex_convexHull ℝ _) i (convex_convexHull ℝ _) j (face hw)
    (fun y hy x hx => see y ⟨inc hy.2,cl.frontier_subset (face hv hy.1)⟩ x (sub hx))
  exact ⟨L,pos,fun q => f _ (subset_convexHull ℝ _ (mem_range_self q)),
    fun q => g _ (subset_convexHull ℝ _ (mem_range_self q))⟩

theorem facing_iff (cl : IsClosed K) (reg : closure (interior K) = K)
    (s : Surface K B) (fr : p ∈ frontier K) :
    FacingPlanes B p ↔ LocalKernel K p :=
  ⟨fun h => h.kernel cl reg s fr,facing_of_kernel cl s⟩

theorem domain_test (d : Puncturable K) (s : Surface K B) :
    Domain K ↔ ∀ p, ListedPoint B p → 4 ≤ (adjacent B p).ncard →
      ¬ FacingPlanes B p → Chart K p := by
  constructor
  · rintro D _ ⟨v,b,i,rfl⟩ _ _
    exact (domain_iff_corners d s).mp D _ b i
  intro test
  apply (check_high_valence d s).mpr
  intro x h a _
  by_cases b : FacingPlanes B x
  · obtain ⟨v,t,i,rfl⟩ := h
    have fr : v i ∈ frontier K := (s.skin _).mpr
      ⟨v,t,subset_convexHull ℝ _ (mem_range_self i)⟩
    exact local_chart d.compact (d.compact.isClosed.frontier_subset fr)
      (b.kernel d.compact.isClosed d.solid s fr)
  exact test _ h a b

theorem sphere_test (s : Sphere B) :
    (∃ K, Domain K ∧ Surface K B) ↔ ∀ p, ListedPoint B p →
      4 ≤ (adjacent B p).ncard → ¬ FacingPlanes B p → Chart (enclosed B) p := by
  obtain ⟨d,t⟩ := s.puncturable
  rw [embedded_corners s,← domain_iff_corners d t,domain_test d t]

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
