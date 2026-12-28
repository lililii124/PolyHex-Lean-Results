import PanelNormals
import ExactSkin

namespace PolyHex.Prescribed.Unnumbered.PanelTest
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {v : Tuple} {p : X}

def patch (B : Finset Tuple) (v : Tuple) := (⋃ w : {w : B // w.val ≠ v}, body w.val.val)ᶜ

theorem op (B : Finset Tuple) (v : Tuple) : IsOpen (patch B v) :=
  (isClosed_iUnion_of_finite (fun w : {w : B // w.val ≠ v} =>
    (finite_range w.val.val).isClosed_convexHull)).isOpen_compl

theorem inside : p ∈ patch B v ↔ ∀ w ∈ B, p ∈ body w → w = v := by
  constructor
  · intro m w b h
    exact by_contra fun n => m (mem_iUnion.mpr ⟨⟨⟨w,b⟩,n⟩,h⟩)
  intro f t
  obtain ⟨w,k⟩ := mem_iUnion.mp t
  exact w.property (f _ w.val.property k)

theorem single (s : Surface K B) (m : p ∈ patch B v) (h : p ∈ frontier K) :
    p ∈ body v := by
  obtain ⟨w,a,b⟩ := (s.skin _).mp h
  rwa [inside.mp m _ a b] at b

theorem center (s : Surface K B) (a : v ∈ B)
    (m : p ∈ openSegment ℝ (v 0) (v 2) ∩ openSegment ℝ (v 1) (v 3)) :
    p ∈ body v ∩ patch B v := by
  obtain ⟨g,rfl⟩ := (s.strict _ a).exists_quad
  have k := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 m.1
  refine ⟨k,inside.mpr ?_⟩
  intro w b h
  by_contra n
  have cv := g.convex.inter (convex_convexHull ℝ (range w))
  obtain ⟨ex,no⟩ := (contact_iff g cv).mp (s.meet _ a _ b (Ne.symm n))
  exact no (g.center_forces ex cv ⟨k,h⟩ m.1 m.2)

theorem within (s : Surface K B) (a : v ∈ B) {x y : X}
    (h : x ∈ body v ∩ patch B v) (k : y ∈ body v ∩ patch B v) :
    segment ℝ x y ⊆ patch B v := by
  intro z hz
  by_cases u : x = z
  · exact u ▸ h.2
  by_cases t : y = z
  · exact t ▸ k.2
  apply inside.mpr
  intro w b m
  by_contra n
  obtain ⟨g,rfl⟩ := (s.strict _ a).exists_quad
  have cv := g.convex.inter (convex_convexHull ℝ (range w))
  have ex := ((contact_iff g cv).mp (s.meet _ a _ b (Ne.symm n))).1
  have hit := ex.2 h.1 k.1 ⟨g.convex.segment_subset h.1 k.1 hz,m⟩
    (mem_openSegment_of_ne_left_right u t hz)
  exact n (inside.mp h.2 _ b hit.1.2)

end PolyHex.Prescribed.Unnumbered.PanelTest
