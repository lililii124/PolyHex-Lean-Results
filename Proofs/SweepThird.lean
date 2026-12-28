import BoundaryStart

namespace PolyHex.Prescribed.Unnumbered.Sweep
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v x y z : X} {j : Fin F × Bool}

def nodes (t : Refined Q diag T) (j : Fin F × Bool) : Set X :=
  {x | x ∈ Q.triangle diag j ∧ ∃ i, x ∈ range (t.vertices i)}

def arcs (t : Refined Q diag T) (j : Fin F × Bool) : Set (X × X) :=
  {p | p.1 ∈ nodes t j ∧ p.2 ∈ t.rim p.1 ∧ p.2 ∈ Q.triangle diag j}

theorem finite_nodes (t : Refined Q diag T) (j) : (nodes t j).Finite := by
  refine (finite_range (fun p : Fin T × Fin 4 => t.vertices p.1 p.2)).subset ?_
  rintro x ⟨_,i,a,h⟩
  exact ⟨(i,a),h⟩

theorem off_line (Q : Grid K F q) (diag) (j : Fin F × Bool) (x y : X) :
    ∃ w ∈ Q.triangle diag j, w ∉ affineSpan ℝ ({x,y} : Set X) := by
  let s := halfTriple (Q.quad j.1) (diag j.1) j.2
  have no : ¬ range s ⊆ (affineSpan ℝ ({x,y} : Set X) : Set X) := by
    intro a
    exact (collinear_iff_not_affineIndependent.mp (collinear_of_span
      (collinear_pair ℝ x y) a)) (half_independent _ _ _)
  obtain ⟨w,m,n⟩ := Set.not_subset.mp no
  refine ⟨w,?_,n⟩
  rw [Grid.triangle,← half_hull]
  exact subset_convexHull ℝ _ m

theorem move_off {V U : Set X} (m : x ∈ affineSpan ℝ V) (n : y ∉ affineSpan ℝ V)
    (o : IsOpen U) (a : x ∈ U) :
    ∃ z ∈ U, z ∈ openSegment ℝ x y ∧ z ∉ affineSpan ℝ V := by
  obtain ⟨z,u,b⟩ := FacetGeometry.near_point o a y
  refine ⟨z,u,b,fun h => n ?_⟩
  rw [openSegment_eq_image_lineMap] at b
  obtain ⟨r,p,rfl⟩ := b
  have q := AffineMap.lineMap_mem r⁻¹ m h
  rwa [AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module',add_sub_cancel_right,
    smul_smul,inv_mul_cancel₀ p.1.ne',one_smul,sub_add_cancel] at q

/-- Every ordered pair of neighboring old vertices on one prescribed
triangle lies in a three-corner trace of a single tetrahedron. -/
theorem third (a : (x,y) ∈ arcs t j) :
    ∃ i z, x ∈ range (t.vertices i) ∧ y ∈ range (t.vertices i) ∧
      z ∈ Q.triangle diag j ∩ range (t.vertices i) ∧ y ≠ z ∧ x ≠ z := by
  obtain ⟨⟨mx,k,cx⟩,⟨⟨l,lx,ly⟩,⟨k',b,cy⟩,_⟩,my⟩ := a
  let p := (1/2:ℝ) • x + (1/2:ℝ) • y
  have xy : p ∈ openSegment ℝ x y :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have xy' := openSegment_subset_segment ℝ _ _ xy
  have plane : p ∈ affineSpan ℝ ({x,y} : Set X) := by
    apply convexHull_subset_affineSpan _
    rwa [convexHull_pair]
  have cv : Convex ℝ (Q.triangle diag j) := halfQuad_convex _ _ _
  have mp := cv.segment_subset mx my xy'
  obtain ⟨w,u,v⟩ := off_line Q diag j x y
  obtain ⟨U,o,near,keep⟩ := t.incident_near p
  obtain ⟨r,tiny,seg,out⟩ := move_off plane v o near
  have mr := cv.segment_subset mp u (openSegment_subset_segment ℝ _ _ seg)
  have kr := t.closed.frontier_subset ((Q.triangle_skin diag r).mpr ⟨j,mr⟩)
  obtain ⟨i,ir⟩ := (t.cover r).mp kr
  have ip := keep r tiny i ir
  have lp : p ∈ Tet (t.vertices l) := (convex_convexHull ℝ _).segment_subset lx ly xy'
  have both := (t.contact l i).2 lx ly ⟨lp,ip⟩ xy
  have h := t.transfer_vertex cx i both.1.2
  have g := t.transfer_vertex (j:=k') ⟨b,cy⟩ i both.2.2
  have gen := PyramidFaces.generated_by_vertices ((convex_convexHull ℝ _).inter cv) (t.trace i j)
  have no : ¬ range (t.vertices i) ∩ (Tet (t.vertices i) ∩ Q.triangle diag j) ⊆ ({x,y} : Set X) := by
    intro sub
    exact out (convexHull_subset_affineSpan _ (convexHull_mono sub (gen.subset ⟨ir,mr⟩)))
  obtain ⟨z,⟨f,_,hz⟩,n⟩ := Set.not_subset.mp no
  exact ⟨i,z,h,g,⟨hz,f⟩,fun e => n (Or.inr e.symm),fun e => n (Or.inl e.symm)⟩

end PolyHex.Prescribed.Unnumbered.Sweep
