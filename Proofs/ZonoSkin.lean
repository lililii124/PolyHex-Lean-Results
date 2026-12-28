import ZonoUnique
import ZonoPrism

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
noncomputable section

theorem same_quad {g q : Quad} (e : IsExtreme ℝ q.body g.body) : g.body = q.body := by
  have name (i : Fin 4) : q.v ⁻¹' {g.v i} ≠ ∅ := by
    obtain ⟨j,h⟩ := extremePoints_convexHull_subset (e.extremePoints_subset_extremePoints
      (g.corners i))
    exact (show (q.v ⁻¹' {g.v i}).Nonempty from ⟨j,h⟩).ne_empty
  choose f h using fun i => nonempty_iff_ne_empty.mpr (name i)
  have val (i) : q.v (f i) = g.v i := h i
  have inj : Function.Injective f := fun i j k => g.inj
    ((val i).symm.trans ((congrArg q.v k).trans (val j)))
  have surj := Finite.surjective_of_injective inj
  refine Subset.antisymm e.1 (convexHull_min ?_ g.convex)
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,rfl⟩ := surj j
  rw [val]
  exact (g.corners i).1

theorem touches {P S : Set X} {g : Quad} (m : g.body ⊆ P) (e : IsExtreme ℝ P S)
    (c : Convex ℝ S) {z : X} (h : z ∈ S)
    (p : z ∈ openSegment ℝ (g.v 0) (g.v 2)) (r : z ∈ openSegment ℝ (g.v 1) (g.v 3)) :
    g.body ⊆ S := by
  have k : IsExtreme ℝ g.body (g.body ∩ S) := by
    refine ⟨inter_subset_left,?_⟩
    intro x a y b u t l
    have q := e.2 (m a) (m b) t.2 l
    exact ⟨⟨a,q.1⟩,⟨b,q.2⟩⟩
  exact (g.center_forces k (g.convex.inter c)
    ⟨g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 p,h⟩ p r).trans inter_subset_right

namespace Data
variable {n : ℕ} (D : Data n) {B : Finset Tuple} {w : Params n}

theorem sub (w : Params n) (f : Triple n) : D.region w f ⊆ D.solid := by
  intro x h
  obtain ⟨t,b,e,_⟩ := D.region_witness h
  exact ⟨t,b,e⟩

theorem cell (w : Params n) (f : Triple n) : ∃ c : HexCell, c.body = D.region w f :=
  (hexCell_iff_unitCube _).mpr (prism (D.base w f) (D.axes f))

theorem outer_panel (a : Admissible D.solid B) (g : D.generic w) {f : Triple n} {S}
    (h : Facet (D.region w f) S) (skin : S ⊆ frontier D.solid) :
    ∃ v ∈ B, S = body v := by
  have ex : IsExtreme ℝ D.solid S := by
    refine ⟨h.1.2.2.2.1.trans (D.sub _ _),?_⟩
    intro x hx y hy z hz line
    have k := D.frontier_extreme a g f hx hy (skin hz) (h.1.2.2.2.1 hz) line
    exact h.1.2.2.2.2 k.1 k.2 hz line
  obtain ⟨c,t⟩ := D.cell w f
  rw [← t] at h
  obtain ⟨i,e⟩ := (c.facet_iff S).mp h
  obtain ⟨P⟩ := c.exists_planes
  let q := P.quad i
  have eq : q.body = S := e
  subst S
  obtain ⟨z,p,r⟩ := q.diagonals
  obtain ⟨v,b,u⟩ := (a.2.1.skin z).mp (skin
    (q.convex.openSegment_subset (q.corners 0).1 (q.corners 2).1 p))
  have face := (a.2.2.2.2 (body v)).mpr ⟨v,b,rfl⟩
  obtain ⟨k,rfl⟩ := (a.2.1.strict _ b).exists_quad
  have inc := touches (g := q) ex.1 face.1.2.2.2 k.convex u p r
  exact ⟨_,b,same_quad (g := q) (q := k) (ex.mono face.1.2.2.2.1 inc)⟩

theorem inner_panel (a : Admissible D.solid B) (g : D.generic w)
    {v : Tuple} (b : v ∈ B) :
    ∃ f : Triple n, Facet (D.region w f) (body v) := by
  obtain ⟨q,rfl⟩ := (a.2.1.strict _ b).exists_quad
  have e : IsExtreme ℝ D.solid q.body := ((a.2.2.2.2 _).mpr ⟨_,b,rfl⟩).1.2.2.2
  have sk : q.body ⊆ frontier D.solid := fun x hx => (a.2.1.skin x).mpr ⟨_,b,hx⟩
  obtain ⟨z,p,r⟩ := q.diagonals
  have qz := q.convex.openSegment_subset (q.corners 0).1 (q.corners 2).1 p
  obtain ⟨f,best⟩ := D.best_exists w z
  have k := D.best_mem g (e.1 qz) best
  have ex : IsExtreme ℝ q.body (q.body ∩ D.region w f) := by
    refine ⟨inter_subset_left,?_⟩
    intro x hx y hy u m l
    have t := D.frontier_extreme a g f (e.1 hx) (e.1 hy) (sk m.1) m.2 l
    exact ⟨⟨hx,t.1⟩,⟨hy,t.2⟩⟩
  obtain ⟨c,t⟩ := D.cell w f
  have inc : q.body ⊆ D.region w f := (q.center_forces ex
    (q.convex.inter (prism (D.base w f) (D.axes f)).2.1) ⟨qz,k⟩ p r).trans inter_subset_right
  have proper : ProperFace (D.region w f) q.body := by
    refine ⟨⟨z,qz⟩,?_,q.convex,e.mono (D.sub w f) inc⟩
    intro eq
    obtain ⟨x,hx⟩ := c.interior_nonempty
    rw [t] at hx
    exact (sk (eq.symm.subset (interior_subset hx))).2 (interior_mono (D.sub w f) hx)
  refine ⟨f,?_⟩
  change Facet (D.region w f) q.body
  rw [← t] at proper ⊢
  obtain ⟨S,s,u⟩ := FacetGeometry.larger_facet c proper
  obtain ⟨i,eq⟩ := (c.facet_iff S).mp s
  obtain ⟨P⟩ := c.exists_planes
  have e' : (P.quad i).body = S := eq
  have equality : q.body = S := (same_quad (g := q) (q := P.quad i)
    (proper.2.2.2.mono (e'.subset.trans s.1.2.2.2.1) (u.trans e'.symm.subset))).trans e'
  rwa [equality]

end Data
end
end PolyHex.Prescribed.Unnumbered.Lift.Zono
