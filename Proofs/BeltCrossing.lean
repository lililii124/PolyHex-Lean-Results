import BeltVertices

namespace PolyHex.Prescribed.Unnumbered.Lift.Belt
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

variable {L : X →ₗ[ℝ] ℝ} {d : ℝ}

theorem raise_at (nz : L ≠ 0) {x : X} (i : x ∈ interior K) :
    ∃ y ∈ K, L x < L y := by
  obtain ⟨w,_,ne⟩ := FacetGeometry.off_plane isOpen_univ univ_nonempty nz 0
  have pos : ∃ u, 0 < L u := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact ⟨-(w-0),by rw [map_neg]; exact neg_pos.mpr e⟩
    exact ⟨_,e⟩
  obtain ⟨v,p⟩ := pos
  obtain ⟨y,hy,r,t,_,ht,sum,eq⟩ := FacetGeometry.near_point isOpen_interior i (x+v)
  refine ⟨y,interior_subset hy,?_⟩
  rw [← eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_add]
  linarith only [mul_pos ht p,congrArg (fun a => a * L x) sum]

theorem plane_of_dependent (u : Fin 4 → X) (dep : ¬ AffineIndependent ℝ u) :
    ∃ L : X →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∀ j, L (u j) = L (u 0) := by
  have lt : vectorSpan ℝ (range u) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    apply dep
    apply (affineIndependent_iff_finrank_vectorSpan_eq ℝ u (n := 3) (Fintype.card_fin 4)).mpr
    rw [eq,finrank_top,Module.finrank_pi,Fintype.card_fin]
  obtain ⟨L,nz,sub⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  refine ⟨L,nz,fun j => sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  exact sub (vsub_mem_vectorSpan ℝ (mem_range_self j) (mem_range_self 0))

theorem up {x y z : X} (hy : L y = d) (s : z ∈ openSegment ℝ x y) :
    d < L x ↔ d < L z := by
  obtain ⟨a,b,ha,_,sum,rfl⟩ := s
  have e : L (a • x + b • y) - d = a * (L x - d) := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hy]
    linarith only [congrArg (fun t => t * d) sum]
  exact ⟨fun h => sub_pos.mp (e.symm ▸ mul_pos ha (sub_pos.mpr h)),fun h =>
    sub_pos.mp ((mul_pos_iff_of_pos_left ha).mp (e ▸ sub_pos.mpr h))⟩

namespace Layout
variable (D : Layout K B)

theorem diag (p) : ∃ z, ∀ j, z ∈ openSegment ℝ
    (D.v (panelVertex p j)) (D.v (panelVertex p (j+2))) := by
  obtain ⟨g,e⟩ := D.quad p
  obtain ⟨z,a,b⟩ := g.diagonals
  have pair (i : Fin 4) : z ∈ openSegment ℝ (g.v i) (g.v (i+2)) := by
    fin_cases i
    · exact a
    · exact b
    · rw [openSegment_symm]; exact a
    · rw [openSegment_symm]; exact b
  refine ⟨z,fun j => ?_⟩
  obtain ⟨k,u⟩ := reading_onto (D.r p) j
  have h := pair k
  rw [e] at h
  change z ∈ openSegment ℝ (D.v (panelVertex p (readAt (D.r p) k)))
    (D.v (panelVertex p (readAt (D.r p) (k+2)))) at h
  rwa [rotate _ _ _ u,u] at h

theorem end_sign (flat : ∀ j, L (D.v (mid j)) = d) (i j)
    (above : d < L (D.v (tip i j))) : ∀ k, d < L (D.v (tip i k)) := by
  have step (u : Fin 4) : d < L (D.v (tip i u)) → d < L (D.v (tip i (u+1))) := by
    obtain ⟨a,b,f,g,h,t⟩ := partner i u
    obtain ⟨_,p⟩ := D.diag (.inr (i,u))
    have q := p a
    have r := p b
    rw [f,g] at q
    rw [h,t] at r
    exact fun x => (up (flat u) r).mpr ((up (flat (u+1)) q).mp x)
  intro k
  rcases (by decide : ∀ j k : Fin 4, k = j ∨ k = j+1 ∨ k = j+1+1 ∨ k = j+1+1+1) j k with
    rfl|rfl|rfl|rfl
  · exact above
  · exact step _ above
  · exact step _ (step _ above)
  · exact step _ (step _ (step _ above))

theorem above (nz : L ≠ 0) (flat : ∀ j, L (D.v (mid j)) = d) :
    ∃ i, ∀ j, d < L (D.v (tip i j)) := by
  obtain ⟨z,hz,line⟩ := D.diagonal_inside
  have level : L z = d := by
    obtain ⟨a,b,_,_,sum,rfl⟩ := line
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,flat,flat,← add_mul,sum,one_mul]
  obtain ⟨y,hy,gt⟩ := raise_at nz hz
  obtain ⟨x,hx,maxi⟩ := D.input.1.compact.exists_isMaxOn D.input.1.connected.nonempty
    (PlaneCut.linear_continuous L).continuousOn
  have bd : x ∈ frontier K := by
    refine ⟨subset_closure hx,fun i => ?_⟩
    obtain ⟨w,hw,h⟩ := raise_at nz i
    exact h.not_le (maxi hw)
  obtain ⟨w,b,m⟩ := (D.input.2.1.skin _).mp bd
  obtain ⟨p,rfl⟩ := (D.faces w).mp b
  by_contra miss
  have sub : range (D.face p) ⊆ {t | L t ≤ d} := by
    rintro _ ⟨k,rfl⟩
    change L (D.v (panelVertex p (readAt (D.r p) k))) ≤ d
    rcases rings (panelVertex p (readAt (D.r p) k)) with ⟨j,e⟩|⟨i,j,e⟩
    · rw [← e,flat]
    rw [← e]
    exact le_of_not_gt fun h => miss ⟨i,D.end_sign flat i j h⟩
  have le : L x ≤ d := convexHull_min sub (convex_halfSpace_le L.isLinear d) m
  exact (gt.trans_le (maxi hy)).not_le (le.trans_eq level.symm)

theorem separate (dep : ¬ AffineIndependent ℝ (D.v ∘ mid)) :
    ∃ L d, Separated D.v L d := by
  obtain ⟨L,nz,flat⟩ := plane_of_dependent _ dep
  let d := L (D.v (mid 0))
  have e (j) : L (D.v (mid j)) = d := flat j
  have e' (j) : (-L) (D.v (mid j)) = -d := congrArg Neg.neg (e j)
  obtain ⟨i,p⟩ := D.above nz e
  obtain ⟨j,q⟩ := D.above (neg_ne_zero.mpr nz) e'
  have lt (k) : L (D.v (tip j k)) < d := neg_lt_neg_iff.mp (q k)
  have diff : i ≠ j := fun eq => (p 0).not_le (by rw [eq]; exact (lt 0).le)
  rcases (by decide : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    i j diff with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨L,d,e,p,lt⟩
  exact ⟨-L,-d,e',q,fun k => neg_lt_neg (p k)⟩

end Layout

end PolyHex.Prescribed.Unnumbered.Lift.Belt
