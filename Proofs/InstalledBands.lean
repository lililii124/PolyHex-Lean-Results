import MirrorBandPanels
import MirrorBandRest
import ChannelComplete
import SharedCap
import SharedWeights

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical MirrorBand
noncomputable section

/-- A frustum in its own weighted chart, with a solid in the same coordinates. -/
structure Band where
  Y : Frustum
  G : SolidHex
  fit : Y.Fits G

namespace Band
def body (B : Band) := B.G.cell.body
def cap (B : Band) (b : Bool) := (B.G.face (if b then 5 else 4)).body
def side (B : Band) := B.Y.side

theorem facet (B : Band) (b) : Facet B.body (B.cap b) := B.G.facet _
theorem cap_eq (B : Band) (b) : B.cap b = B.Y.cap b := by
  cases b
  · exact B.fit.first.symm
  · exact B.fit.last.symm

theorem cap_sub (B : Band) (b) : B.cap b ⊆ B.body := (B.facet b).1.2.2.2.1
theorem cap_away (B : Band) (b) : Disjoint (interior B.body) (B.cap b) := by
  have h := (B.facet b).1
  exact disjoint_left.mpr fun _ hx hy => h.2.1 (FacetGeometry.extreme_interior h.2.2.2 hx hy)

/-- At every common point the two end faces meet in a common face. -/
def Contact (A B : Band) :=
  ∀ x ∈ A.body ∩ B.body, ∃ a b, x ∈ A.cap a ∩ B.cap b ∧
    IsExtreme ℝ (A.cap a) (A.cap a ∩ B.cap b) ∧ IsExtreme ℝ (B.cap b) (B.cap b ∩ A.cap a)

variable {A B : Band}
theorem Contact.swap (h : A.Contact B) : B.Contact A := by
  intro x hx
  obtain ⟨a,b,m,r,s⟩ := h x ⟨hx.2,hx.1⟩
  exact ⟨b,a,⟨m.2,m.1⟩,s,r⟩

theorem contact_eq {a b} (eq : A.cap a = B.cap b) (inc : A.body ∩ B.body ⊆ A.cap a) :
    A.Contact B := by
  intro x hx
  refine ⟨a,b,⟨inc hx,eq.subset (inc hx)⟩,?_⟩
  simp only [eq,inter_self]
  exact ⟨IsExtreme.refl ℝ _,IsExtreme.refl ℝ _⟩

theorem Contact.meet (h : A.Contact B) : IsExtreme ℝ A.body (A.body ∩ B.body) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz line
  obtain ⟨a,b,m,f,_⟩ := h _ hz
  have w := ((A.facet a).1.2.2.2.trans f).2 hx hy m line
  exact ⟨⟨hx,B.cap_sub b w.1.2⟩,⟨hy,B.cap_sub b w.2.2⟩⟩

theorem Contact.sep (h : A.Contact B) : Disjoint (interior A.body) B.body := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨a,_,m,_⟩ := h _ ⟨interior_subset hx,hy⟩
  exact disjoint_left.mp (A.cap_away a) hx m.1

theorem Contact.off (h : A.Contact B) (k) : A.Y.m k ∉ B.body := by
  intro m
  obtain ⟨a,_,z,_⟩ := h _ ⟨A.fit.body.subset (A.Y.m_mem k),m⟩
  exact A.Y.m_off a k ((A.cap_eq a).subset z.1)

theorem caps_disjoint (A : Band) : Disjoint (A.cap false) (A.cap true) := by
  rw [cap_eq,cap_eq,Frustum.cap,Frustum.cap]
  change Disjoint (convexHull ℝ (range A.Y.x)) (convexHull ℝ (range A.Y.y))
  rw [← A.Y.hi_chart.hull,← A.Y.lo_chart.hull]
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have ex : y = x := A.Y.inj (A.Y.model.cap_mem true hy) (A.Y.model.cap_mem false hx) e
  subst y
  let L : X →ₗ[ℝ] ℝ := LinearMap.proj 2
  have top : convexHull ℝ (range A.Y.model.hi) ⊆ {z | 0 < L z} := by
    apply convexHull_min _ (convex_halfSpace_gt L.isLinear 0)
    rintro _ ⟨j,rfl⟩
    exact A.Y.model.height_pos (base_mem j)
  have bottom : convexHull ℝ (range A.Y.model.lo) ⊆ {z | L z < 0} := by
    apply convexHull_min _ (convex_halfSpace_lt L.isLinear 0)
    rintro _ ⟨j,rfl⟩
    exact neg_neg_of_pos (A.Y.model.height_pos (base_mem j))
  exact lt_asymm (show 0 < L x from top hx) (bottom hy)

end Band

variable {I : Type} {K : Set X} {F q : ℕ} {Q : Grid K F q}

def support (G : I → Band) := ⋃ i, (G i).body

/-- Every exposed end is a prescribed quad and every other end has a mate.
The closed remainder must avoid the relative interior of each exposed end. -/
structure Installed (Q : Grid K F q) (R : Set X) (G : I → Band) : Prop where
  cover : K = support G ∪ R
  regular : closure (interior R) = R
  clear : Disjoint (support G) (interior R)
  touch : ∀ i j, i ≠ j → (G i).Contact (G j)
  base : ∀ f, ∃ i b, (G i).cap b = (Q.quad f).body
  ends : ∀ i b, Disjoint (Assembly.relativeInterior ((G i).cap b)) R ∨
    ∃ j, i ≠ j ∧ (G i).cap b ⊆ (G j).body

end
end PolyHex.Prescribed.Unnumbered
