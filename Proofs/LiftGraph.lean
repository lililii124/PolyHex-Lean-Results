import SchlegelLift
namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads Filter Topology
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h l : X → ℝ}

variable {A S : Set X}

theorem mem_graph {z : Y} : z ∈ graph l A ↔ z.1 ∈ A ∧ z.2 = l z.1 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx,rfl⟩
  · exact fun h => ⟨z.1,h.1,Prod.ext rfl h.2.symm⟩

theorem graph_mix (a : Aff l) (x y : X) (r s : ℝ) (rs : r+s = 1) :
    (r • x + s • y,l (r • x + s • y)) = r • (x,l x) + s • (y,l y) :=
  Prod.ext rfl (a.2 x y r s rs)

theorem graph_cv (a : Aff l) (cv : Convex ℝ A) : Convex ℝ (graph l A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ r s hr hs rs
  exact ⟨_,cv hx hy hr hs rs,graph_mix a x y r s rs⟩

theorem graph_hull (a : Aff l) (S : Set X) :
    graph l (convexHull ℝ S) = convexHull ℝ (graph l S) := by
  apply Subset.antisymm _ (convexHull_min (image_mono (subset_convexHull ℝ S))
    (graph_cv a (convex_convexHull ℝ _)))
  have sub : convexHull ℝ S ⊆ {x | (x,l x) ∈ convexHull ℝ (graph l S)} := by
    apply convexHull_min
    · intro x hx
      exact subset_convexHull ℝ (graph l S) ⟨x,hx,rfl⟩
    intro x hx y hy r s hr hs rs
    change (r • x + s • y,l (r • x + s • y)) ∈ convexHull ℝ (graph l S)
    rw [graph_mix a x y r s rs]
    exact (convex_convexHull ℝ _) hx hy hr hs rs
  rintro _ ⟨x,hx,rfl⟩
  exact sub hx

theorem graph_face (a : Aff l) (cv : Convex ℝ S) (ex : IsExtreme ℝ A S) :
    Convex ℝ (graph l S) ∧ IsExtreme ℝ (graph l A) (graph l S) := by
  refine ⟨graph_cv a cv,image_mono ex.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ ⟨r,s,hr,hs,rs,e⟩
  obtain ⟨hx,hy⟩ := ex.2 hx hy hz ⟨r,s,hr,hs,rs,congrArg Prod.fst e⟩
  exact ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩

def ungraph (l : X → ℝ) (S : Set Y) : Set X := {x | (x,l x) ∈ S}

def graphIso (a : Aff l) (A : Set X) : FacePoset A ≃o Poset4 (graph l A) where
  toFun S := ⟨_,graph_face a S.property.1 S.property.2⟩
  invFun S := ⟨ungraph l S.val,by
    refine ⟨?_,fun x hx => (mem_graph.mp (S.property.2.1 hx)).1,?_⟩
    · intro x hx y hy r s hr hs rs
      change (_,l _) ∈ S.val
      rw [graph_mix a x y r s rs]
      exact S.property.1 hx hy hr hs rs
    · rintro x hx y hy _ hz ⟨r,s,hr,hs,rs,rfl⟩
      exact S.property.2.2 (show (x,l x) ∈ graph l A from ⟨x,hx,rfl⟩)
        (show (y,l y) ∈ graph l A from ⟨y,hy,rfl⟩) hz
        ⟨r,s,hr,hs,rs,(graph_mix a x y r s rs).symm⟩⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    exact ⟨fun h => (mem_graph.mp h).1,fun h => ⟨x,h,rfl⟩⟩
  right_inv S := by
    apply Subtype.ext
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hz
      obtain ⟨x,_,rfl⟩ := S.property.2.1 hz
      exact ⟨x,hz,rfl⟩
  map_rel_iff' := by
    intro S T
    change graph l S.val ⊆ graph l T.val ↔ S.val ⊆ T.val
    exact ⟨fun e x hx => (mem_graph.mp (e ⟨x,hx,rfl⟩)).1,fun e => image_mono e⟩

theorem graph_eq_of_support {A : Set X} (eq : equalizer K h l = A) :
    graph h A = graph l A := by
  apply image_congr
  intro x hx
  exact Prod.ext rfl (show x ∈ equalizer K h l from eq.symm ▸ hx).2

theorem slab_cv (r : RegularLift K C h) : Convex ℝ (slab K h) := by
  intro x hx y hy a b ha hb ab
  refine ⟨r.convex.1 hx.1 hy.1 ha hb ab,?_,?_⟩
  · exact (r.convex.2 hx.1 hy.1 ha hb ab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb))
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.2.2)
      (mul_nonpos_of_nonneg_of_nonpos hb hy.2.2)

theorem nonpositive (r : RegularLift K C h) (neg : Negative K h) {x} (hx : x ∈ K) : h x ≤ 0 := by
  by_cases hi : x ∈ interior K
  · exact (neg x hi).le
  · exact (r.boundary x ⟨subset_closure hx,hi⟩).le

theorem slab_open (r : RegularLift K C h) {x : X} {t : ℝ} (hx : x ∈ interior K)
    (ht : h x < t) (lt : t < 0) : (x,t) ∈ interior (slab K h) := by
  have ha : ContinuousAt (fun z : Y => h z.1) (x,t) :=
    (r.cont.continuousAt (mem_interior_iff_mem_nhds.mp hx)).comp continuousAt_fst
  apply mem_interior_iff_mem_nhds.mpr
  have lower : ∀ᶠ z : Y in nhds (x,t), h z.1 < z.2 :=
    ha.eventually_lt continuousAt_snd ht
  have upper : ∀ᶠ z : Y in nhds (x,t), z.2 < 0 :=
    continuousAt_snd.eventually (Iio_mem_nhds lt)
  have base : ∀ᶠ z : Y in nhds (x,t), z.1 ∈ K :=
    continuousAt_fst.eventually (mem_interior_iff_mem_nhds.mp hx)
  exact (base.and (lower.and upper)).mono fun _ a => ⟨a.1,a.2.1.le,a.2.2.le⟩
end PolyHex.Prescribed.Unnumbered.Lift
