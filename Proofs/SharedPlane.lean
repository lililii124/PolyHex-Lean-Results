import FreeHinges

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {L : ↥C → X → ℝ}

namespace Across

theorem distinct {A D : ↥C} (e : Facet A.val (A.val ∩ D.val)) : A ≠ D :=
  fun ne => e.1.2.1 (by rw [ne,inter_self])

theorem quadrilateral (m : Mesh K B C) (A : ↥C) {S} (e : Facet A.val S) :
    ∃ q : Quad, q.body = S := by
  obtain ⟨H,u⟩ := (hexCell_iff_unitCube _).mpr
    ⟨m.compact _ A.property,m.convex _ A.property,m.cube _ A.property⟩
  obtain ⟨i,b⟩ := (H.facet_iff S).mp (by rw [u]; exact e)
  obtain ⟨P⟩ := H.exists_planes
  exact ⟨P.quad i,b⟩

theorem other (m : Mesh K B C) {A D : ↥C} (e : Facet A.val (A.val ∩ D.val)) :
    Facet D.val (D.val ∩ A.val) := by
  rw [inter_comm]
  obtain ⟨g,h⟩ := quadrilateral m A e
  have proper : ProperFace D.val (A.val ∩ D.val) := by
    refine ⟨e.1.1,?_,e.1.2.2.1,by rw [inter_comm]; exact m.meet _ D.property _ A.property⟩
    intro eq
    obtain ⟨x,hx⟩ := m.full D.property
    exact distinct e (private_interior m hx (eq.symm.subset (interior_subset hx)).1).symm
  obtain ⟨H,u⟩ := (hexCell_iff_unitCube _).mpr
    ⟨m.compact _ D.property,m.convex _ D.property,m.cube _ D.property⟩
  obtain ⟨T,f,sub⟩ := FacetGeometry.larger_facet H (by rw [u]; exact proper :
    ProperFace H.body (A.val ∩ D.val))
  rw [u] at f
  obtain ⟨q,b⟩ := quadrilateral m D f
  have ex := proper.2.2.2.mono f.1.2.2.2.1 sub
  rw [← h,← b] at ex
  rw [← h,Quad.rigid ex,b]
  exact f

theorem negative_off {A S : Set X} (f : Facet A S) (cv : Convex ℝ A) {l : X → ℝ}
    (a : Aff l) (z : ∀ x ∈ S, l x = 0) (le : ∀ x ∈ A, l x ≤ 0)
    (wit : ∃ x ∈ A, l x < 0) : ∀ x ∈ A, x ∉ S → l x < 0 := by
  let T := {x | x ∈ A ∧ l x = 0}
  have sub : S ⊆ T := fun x hx => ⟨f.1.2.2.2.1 hx,z _ hx⟩
  have prop : ProperFace A T := by
    refine ⟨f.1.1.mono sub,?_,?_,fun _ h => h.1,?_⟩
    · intro e
      obtain ⟨x,hx,p⟩ := wit
      exact p.ne (show x ∈ T from e.symm.subset hx).2
    · rintro x ⟨hx,p⟩ y ⟨hy,q⟩ u v hu hv sum
      exact ⟨cv hx hy hu hv sum,by rw [a.2 _ _ _ _ sum,p,q]; simp⟩
    · rintro x hx y hy _ hit ⟨u,v,hu,hv,sum,rfl⟩
      have h := hit.2
      rw [a.2 _ _ _ _ sum] at h
      have l₁ := mul_nonpos_of_nonneg_of_nonpos hu.le (le _ hx)
      have l₂ := mul_nonpos_of_nonneg_of_nonpos hv.le (le _ hy)
      exact ⟨⟨hx,mul_left_cancel₀ hu.ne' (by rw [mul_zero]; linarith only [h,l₁,l₂])⟩,
        ⟨hy,mul_left_cancel₀ hv.ne' (by rw [mul_zero]; linarith only [h,l₁,l₂])⟩⟩
  have eq := f.2 T prop sub
  exact fun x hx miss => lt_of_le_of_ne (le _ hx) fun h => miss (eq.symm.subset ⟨hx,h⟩)

/-- The separating plane vanishes on exactly the common face in either cell. -/
theorem plane (m : Mesh K B C) {A D : ↥C} (e : Facet A.val (A.val ∩ D.val)) :
    ∃ l, Aff l ∧ (∀ x ∈ A.val ∩ D.val, l x = 0) ∧
      (∀ x ∈ A.val, x ∉ D.val → l x < 0) ∧ (∀ x ∈ D.val, x ∉ A.val → 0 < l x) := by
  have ca := m.convex _ A.property
  have cd := m.convex _ D.property
  have ds : Disjoint (interior A.val) (interior D.val) :=
    Set.disjoint_left.mpr fun _ a d => distinct e (private_interior m a (interior_subset d))
  obtain ⟨F,z,u,v⟩ := geometric_hahn_banach_open_open ca.interior isOpen_interior
    cd.interior isOpen_interior ds
  let l := fun x => F x - z
  have aff : Aff l := by
    refine ⟨F.continuous.sub continuous_const,?_⟩
    intro x y a b sum
    simp only [l,map_add,map_smul,smul_eq_mul]
    linarith only [congrArg (fun k => k * z) sum]
  have a : A.val ⊆ {x | l x ≤ 0} := by
    rw [← Residue.regular_convex (m.compact _ A.property).isClosed ca (m.full A.property)]
    exact closure_minimal (fun x hx => sub_nonpos.mpr (u _ hx).le)
      (isClosed_le aff.1 continuous_const)
  have d : D.val ⊆ {x | 0 ≤ l x} := by
    rw [← Residue.regular_convex (m.compact _ D.property).isClosed cd (m.full D.property)]
    exact closure_minimal (fun x hx => sub_nonneg.mpr (v _ hx).le)
      (isClosed_le continuous_const aff.1)
  have both (x) (h : x ∈ A.val ∩ D.val) : l x = 0 := le_antisymm (a h.1) (d h.2)
  obtain ⟨x,hx⟩ := m.full A.property
  obtain ⟨y,hy⟩ := m.full D.property
  have b : Aff (fun w => -l w) := by
    refine ⟨aff.1.neg,fun i j r s sum => ?_⟩
    dsimp only
    rw [aff.2 i j r s sum]
    ring
  refine ⟨l,aff,both,fun w h out => negative_off e ca aff both (fun _ k => a k)
    ⟨x,interior_subset hx,sub_neg.mpr (u _ hx)⟩ w h (fun i => out i.2),?_⟩
  intro w h out
  exact neg_neg_iff_pos.mp (negative_off (other m e) cd b
    (fun i k => neg_eq_zero.mpr (both i ⟨k.2,k.1⟩)) (fun _ k => neg_nonpos.mpr (d k))
    ⟨y,interior_subset hy,neg_neg_of_pos (sub_pos.mpr (v _ hy))⟩ w h (fun i => out i.2))

end Across

end PolyHex.Prescribed.Unnumbered.Lift
