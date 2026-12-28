import SwitchSides

namespace PolyHex.Prescribed.Unnumbered.Switch
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)
  (δ : Fin F → Bool)

theorem half_vertices (g : Quad) (d b : Bool) :
    range (halfTriple g d b) ⊆ range g.v := by
  rintro x ⟨i,rfl⟩
  fin_cases i <;> exact ⟨_,rfl⟩

def rays (Q : Grid K F q) (δ : Fin F → Bool) (z : Fin F → X)
    (j : Fin F × Bool) : Fin 4 → X :=
  Fin.cons (z j.1) (halfTriple (Q.quad j.1) (δ j.1) j.2)

theorem rays_tet (f : Fin F) (b : Bool) :
    Tet (rays Q δ z (f,b)) = peak (z f) (Q.triangle δ (f,b)) := by
  rw [rays,PyramidFaces.tet_eq,half_hull]
  rfl

include p in
theorem rays_full (f : Fin F) (b : Bool) :
    AffineIndependent ℝ (rays Q δ z (f,b)) :=
  ConeSimplex.independent_cons_of_not_mem (half_independent _ _ _)
    (fun h => p.apex_not_span (mem_univ f) (affineSpan_mono ℝ (half_vertices _ _ _) h))

include p in
theorem on_base (f : Fin F) (b : Bool) {x : X} (hx : x ∈ (Q.quad f).body) :
    x ∈ peak (z f) (Q.triangle δ (f,b)) ↔ x ∈ Q.triangle δ (f,b) := by
  refine ⟨fun h => ?_,fun h => peak_base _ _ h⟩
  apply (Q.quad f).peak_project (p.full (mem_univ f))
    (halfQuad_convex _ _ _) (halfQuad_subset _ _ _) hx zero_lt_one
  simpa only [one_smul,add_sub_cancel] using h

include p in
theorem overlap (f : Fin F) (b c : Bool) :
    peak (z f) (Q.triangle δ (f,b)) ∩ peak (z f) (Q.triangle δ (f,c)) =
    peak (z f) (Q.triangle δ (f,b) ∩ Q.triangle δ (f,c)) := by
  refine Subset.antisymm ?_ (subset_inter
    (convexHull_mono (insert_subset_insert inter_subset_left))
    (convexHull_mono (insert_subset_insert inter_subset_right)))
  rintro x ⟨a,h⟩
  have cv : Convex ℝ (Q.triangle δ (f,b)) := halfQuad_convex _ _ _
  have cw : Convex ℝ (Q.triangle δ (f,c)) := halfQuad_convex _ _ _
  unfold peak at a ⊢
  rw [← Cone.cone_hull _ cv] at a
  rw [← Cone.cone_hull _ (cv.inter cw)]
  rcases a with eq|k
  · exact Or.inl eq
  obtain ⟨u,hu,seg⟩ := mem_iUnion₂.mp k
  rw [segment_eq_image'] at seg
  obtain ⟨t,ht,rfl⟩ := seg
  rcases ht.1.eq_or_lt with e|pos
  · exact Or.inl (by simp only [← e,zero_smul,add_zero])
  have other := (Q.quad f).peak_project (p.full (mem_univ f)) cw
    (halfQuad_subset _ _ _) (halfQuad_subset _ _ _ hu) pos h
  refine Or.inr (mem_iUnion₂.mpr ⟨u,⟨hu,other⟩,?_⟩)
  rw [segment_eq_image']
  exact ⟨t,ht,rfl⟩

include p in
theorem local_contact (f : Fin F) (b c : Bool) :
    IsExtreme ℝ (peak (z f) (Q.triangle δ (f,b)))
      (peak (z f) (Q.triangle δ (f,b)) ∩ peak (z f) (Q.triangle δ (f,c))) := by
  rw [overlap p δ]
  have h := Q.triangle_contact δ (f,b) (f,c)
  have u : Q.triangle δ (f,b) = convexHull ℝ (range (halfTriple (Q.quad f) (δ f) b)) :=
    (half_hull _ _ _).symm
  refine (show IsExtreme ℝ (peak (z f) (Q.triangle δ (f,b)))
    (peak (z f) (Q.triangle δ (f,b) ∩ Q.triangle δ (f,c))) from ?_)
  nth_rw 1 [u]
  exact PyramidFaces.cone_extreme (rays_full p δ f b)
    ((halfQuad_convex _ _ _).inter (halfQuad_convex _ _ _)) (by rw [← u]; exact h)

end PolyHex.Prescribed.Unnumbered.Switch
