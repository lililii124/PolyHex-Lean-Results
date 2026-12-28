import CoherentMesh
import AlmostCubical

namespace PolyHex.Prescribed.Unnumbered.Lift.Coherent
open Set Cubical BoundaryQuads Filter Topology
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h : X → ℝ}

theorem free_slab_cv (r : Coherent K C h) : Convex ℝ (slab K h) := by
  intro x hx y hy a b ha hb ab
  refine ⟨r.convex.1 hx.1 hy.1 ha hb ab,?_,?_⟩
  · exact (r.convex.2 hx.1 hy.1 ha hb ab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb))
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.2.2)
      (mul_nonpos_of_nonneg_of_nonpos hb hy.2.2)

theorem free_slab_open (r : Coherent K C h) {x : X} {t : ℝ} (hx : x ∈ interior K)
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

variable (m : Mesh K B C) (r : Coherent K C h) (neg : ∀ x ∈ K, h x < 0)
include neg in
theorem free_endpoints {x} (hx : x ∈ K) :
    (x,0) ∈ slab K h ∧ (x,h x) ∈ slab K h := by
  have a := (neg _ hx).le
  exact ⟨⟨hx,a,le_rfl⟩,⟨hx,le_rfl,a⟩⟩

include m r neg in
theorem free_finite_hull :
    ∃ V : Set Y, V.Finite ∧ slab K h = convexHull ℝ V := by
  let W := ⋃ A : ↥C, A.val.extremePoints ℝ
  have fw : W.Finite := finite_iUnion (fun A => (vertices m A.property).1)
  have sub : W ⊆ K := by
    intro x hx
    obtain ⟨A,ha⟩ := mem_iUnion.mp hx
    exact within m A.property ha.1
  let V := top W ∪ graph h W
  have inc : V ⊆ slab K h := by
    rintro z (⟨x,a,rfl⟩|⟨x,a,rfl⟩)
    · exact (free_endpoints neg (sub a)).1
    · exact (free_endpoints neg (sub a)).2
  refine ⟨V,(fw.image _).union (fw.image _),Subset.antisymm ?_ (convexHull_min inc (free_slab_cv r))⟩
  rintro ⟨x,t⟩ ⟨hx,lo,hi⟩
  obtain ⟨A,a,xa⟩ := (m.cover x).mp hx
  have va : A.extremePoints ℝ ⊆ W := fun _ h => mem_iUnion.mpr ⟨⟨A,a⟩,h⟩
  have endpt (g : X → ℝ) (hg : Aff g) (gv : graph g (A.extremePoints ℝ) ⊆ V) :
      (x,g x) ∈ convexHull ℝ V := by
    apply convexHull_mono gv
    rw [← graph_hull hg,← (vertices m a).2]
    exact ⟨x,xa,rfl⟩
  have cap := endpt _ (show Aff (fun _ => 0) from ⟨continuous_const,by intros; simp⟩)
    ((image_mono va).trans subset_union_left)
  obtain ⟨l,hl,_,eq⟩ := r.supports A a
  have onA (z) (hz : z ∈ A) : h z = l z := (show z ∈ equalizer K h l from eq.symm.subset hz).2
  have side : (x,h x) ∈ convexHull ℝ V := by
    rw [onA x xa]
    apply endpt l hl
    rintro _ ⟨y,b,rfl⟩
    exact Or.inr ⟨y,va b,Prod.ext rfl (onA y b.1)⟩
  have p : t ∈ segment ℝ (h x) 0 := by
    rw [segment_eq_Icc ((neg _ hx).le)]
    exact ⟨lo,hi⟩
  obtain ⟨a,b,ha,hb,sum,e⟩ := p
  apply (convex_convexHull ℝ V).segment_subset side cap
  exact ⟨a,b,ha,hb,sum,Prod.ext (show a • x + b • x = x by rw [← add_smul,sum,one_smul]) e⟩

include m r neg in
theorem free_poly (d : Domain K) : Poly4 (slab K h) := by
  obtain ⟨V,v,e⟩ := free_finite_hull m r neg
  obtain ⟨x,hx⟩ := interior_point d
  obtain ⟨t,lt,gt⟩ := exists_between (neg x (interior_subset hx))
  exact ⟨⟨_,free_slab_open r hx lt gt⟩,e.symm ▸ v.isCompact_convexHull,free_slab_cv r,V,v,e⟩

end PolyHex.Prescribed.Unnumbered.Lift.Coherent
