import CoherentSlab

namespace PolyHex.Prescribed.Unnumbered.Lift.Coherent
open Set Cubical BoundaryQuads Filter Topology
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h : X → ℝ}
variable (m : Mesh K B C) (r : Coherent K C h) (neg : ∀ x ∈ K, h x < 0)

include r neg in
theorem free_top_proper (d : Domain K) : Proper4 (slab K h) (top K) := by
  obtain ⟨x,hx⟩ := interior_point d
  refine ⟨⟨_,x,interior_subset hx,rfl⟩,?_,graph_cv zero_aff r.convex.1,?_,?_⟩
  · intro e
    have hit : (x,h x) ∈ top K := e.symm.subset (free_endpoints neg (interior_subset hx)).2
    exact (neg x (interior_subset hx)).ne (mem_graph.mp hit).2
  · rintro _ ⟨y,hy,rfl⟩
    exact (free_endpoints neg hy).1
  · rintro a ha b hb _ hz ⟨s,t,hs,ht,sum,rfl⟩
    have e : s * a.2 + t * b.2 = 0 := (mem_graph.mp hz).2
    have u := mul_nonpos_of_nonneg_of_nonpos hs.le ha.2.2
    have v := mul_nonpos_of_nonneg_of_nonpos ht.le hb.2.2
    exact ⟨mem_graph.mpr ⟨ha.1,mul_left_cancel₀ hs.ne' (by rw [mul_zero]; linarith only [e,u,v])⟩,
      mem_graph.mpr ⟨hb.1,mul_left_cancel₀ ht.ne' (by rw [mul_zero]; linarith only [e,u,v])⟩⟩

include m r neg in
theorem free_bottom_proper {A} (a : A ∈ C) :
    Proper4 (slab K h) (graph h A) ∧
    Nonempty (Poset4 (graph h A) ≃o FacePoset CubeExample.cube) := by
  obtain ⟨l,aff,sup,eq⟩ := r.supports A a
  rw [graph_eq_of_support eq]
  obtain ⟨x,hx⟩ := m.full a
  have inK := interior_mono (within m a) hx
  have along {y} (hy : y ∈ A) : h y = l y := (eq.symm.subset hy).2
  have flat (z : Y) (hz : z ∈ slab K h) (e : z.2 = l z.1) : z ∈ graph l A :=
    mem_graph.mpr ⟨eq.subset ⟨hz.1,le_antisymm (hz.2.1.trans_eq e) (sup _ hz.1)⟩,e⟩
  obtain ⟨iso⟩ := m.cube _ a
  refine ⟨⟨⟨_,x,interior_subset hx,rfl⟩,?_,graph_cv aff (m.convex _ a),?_,?_⟩,
    ⟨(graphIso aff A).symm.trans iso⟩⟩
  · intro e
    have hit := e.symm.subset (free_endpoints neg (interior_subset inK)).1
    exact (neg x (interior_subset inK)).ne ((along (interior_subset hx)).trans (mem_graph.mp hit).2.symm)
  · rintro _ ⟨y,hy,rfl⟩
    change (y,l y) ∈ slab K h
    rw [← along hy]
    exact (free_endpoints neg (within m a hy)).2
  · rintro y hy z hz _ hit ⟨s,t,hs,ht,sum,rfl⟩
    have e : s * y.2 + t * z.2 = l (s • y.1 + t • z.1) := (mem_graph.mp hit).2
    rw [aff.2 _ _ _ _ sum] at e
    have u := mul_le_mul_of_nonneg_left ((sup _ hy.1).trans hy.2.1) hs.le
    have v := mul_le_mul_of_nonneg_left ((sup _ hz.1).trans hz.2.1) ht.le
    exact ⟨flat y hy (mul_left_cancel₀ hs.ne' (by linarith only [e,u,v])),
      flat z hz (mul_left_cancel₀ ht.ne' (by linarith only [e,u,v]))⟩

end PolyHex.Prescribed.Unnumbered.Lift.Coherent
