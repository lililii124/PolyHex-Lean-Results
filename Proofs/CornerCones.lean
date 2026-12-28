import CornerRegions

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K U : Set X} {B : Finset Tuple} {p : X}

theorem many_planes (d : Puncturable K) (o : IsOpen U) (m : p ∈ U)
    (fr : p ∈ frontier K) {A : Set (X →ₗ[ℝ] ℝ)} (f : A.Finite)
    {w} (good : ∀ L ∈ A, 0 < L w)
    (skin : ∀ x ∈ U ∩ frontier K, (∃ L ∈ A, L x = L p) ∧ ∀ L ∈ A, L p ≤ L x) :
    LocalKernel K p := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp o p m
  let D := Metric.ball p r
  have op : IsOpen D := Metric.isOpen_ball
  have md : p ∈ D := Metric.mem_ball_self hr
  have cv : Convex ℝ D := convex_ball p r
  obtain ⟨a,b⟩ := approach op md good
  have conn := outside_connected cv (Nonempty.of_closure (show
    (closure (D ∩ low A p)).Nonempty from ⟨p,b⟩))
  refine WeakProof.two_sides d fr op md (op.inter (high_open f p)) a
    (op.inter (low_open f p)) b (cv.inter (high_convex A p)).isPreconnected conn ?_ ?_ ?_ ?_
  · rintro x ⟨h,l⟩ i
    obtain ⟨L,u,v⟩ := (skin x ⟨sub h,i⟩).1
    exact (l L u).ne v.symm
  · rintro x ⟨h,L,u,v⟩ i
    exact not_le_of_gt v ((skin x ⟨sub h,i⟩).2 L u)
  · rintro y hy n z ⟨hz,t⟩ x hx
    exact ⟨cv.openSegment_subset hy hz hx,fun L u =>
      above L (le_of_not_gt fun k => n ⟨hy,L,u,k⟩) (t L u) hx⟩
  · rintro y hy n z ⟨hz,t⟩ x hx
    have fail : ¬ ∀ L ∈ A, L p < L y := fun q => n ⟨hy,q⟩
    push_neg at fail
    obtain ⟨L,u,a⟩ := fail
    exact ⟨cv.openSegment_subset hy hz hx,L,u,below L a (t L u) hx⟩

theorem CornerCone.kernel (d : Puncturable K) (s : Surface K B) (fr : p ∈ frontier K)
    (c : CornerCone B p) : LocalKernel K p := by
  obtain ⟨A,fin,⟨w,pos⟩,test⟩ := c
  obtain ⟨_,G,l⟩ := s.grid
  obtain ⟨U,o,m,near⟩ := G.quads_near p
  refine many_planes d o m fr fin pos ?_
  intro x hx
  obtain ⟨i,a,b⟩ := near x hx
  obtain ⟨⟨L,u,e⟩,z⟩ := test _ (l.all i) a
  refine ⟨⟨L,u,?_⟩,?_⟩
  · exact convexHull_min (show range (G.quad i).v ⊆ {y | L y = L p} from
      by rintro _ ⟨j,rfl⟩; exact e j) (convex_hyperplane L.isLinear (L p)) b
  · intro M h
    exact convexHull_min (show range (G.quad i).v ⊆ {y | M p ≤ M y} from
      by rintro _ ⟨j,rfl⟩; exact z M h j) (convex_halfSpace_ge M.isLinear (M p)) b

theorem domain_of_cones (d : Puncturable K) (s : Surface K B)
    (c : ∀ v ∈ B, ∀ i, CornerCone B (v i)) : Domain K := by
  apply (domain_iff_corners d s).mpr
  intro v b i
  have hit : v i ∈ frontier K := (s.skin _).mpr ⟨v,b,subset_convexHull ℝ _ (mem_range_self i)⟩
  exact local_chart d.compact (d.compact.isClosed.frontier_subset hit)
    ((c v b i).kernel d s hit)

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
