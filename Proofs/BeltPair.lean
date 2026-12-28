import BeltPlanes

namespace PolyHex.Prescribed.Unnumbered.Lift.Belt
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace Layout
variable (D : Layout K B)

include D in
theorem pieces (dep : ¬ AffineIndependent ℝ (D.v ∘ mid)) :
    (∀ i, Nonempty (HexSupport.Planes (D.block i))) ∧
    (∀ x, x ∈ K ↔ ∃ i, x ∈ D.region i) ∧ D.region 0 ∩ D.region 1 = D.waist := by
  obtain ⟨L,d,flat,b,t⟩ := D.separate dep
  obtain ⟨P,lo,eq⟩ := D.section_eq 0 L d flat b
  obtain ⟨Q,hi,_⟩ := D.section_eq 1 (-L) (-d) (fun j => congrArg Neg.neg (flat j))
    (fun j => neg_lt_neg (t j))
  have right : D.region 1 = K ∩ {x | L x ≤ d} := by
    rw [hi]
    simp only [LinearMap.neg_apply,neg_le_neg_iff]
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact P
    exact Q
  · intro x
    constructor
    · intro h
      rcases le_total d (L x) with e|e
      · exact ⟨0,lo.symm.subset ⟨h,e⟩⟩
      · exact ⟨1,right.symm.subset ⟨h,e⟩⟩
    · rintro ⟨i,h⟩
      fin_cases i
      · exact (lo.subset h).1
      exact (right.subset h).1
  · rw [eq,right,lo]
    ext x
    change ((x ∈ K ∧ d ≤ L x) ∧ x ∈ K ∧ L x ≤ d) ↔ ((x ∈ K ∧ d ≤ L x) ∧ L x = d)
    exact ⟨fun h => ⟨h.1,le_antisymm h.2.2 h.1.2⟩,fun h => ⟨h.1,h.1.1,h.2.le⟩⟩

theorem pair (dep : ¬ AffineIndependent ℝ (D.v ∘ mid)) :
    ∃ C, Mesh K B C ∧ C.card = 2 := by
  classical
  obtain ⟨cert,cover,meet⟩ := D.pieces dep
  let P := fun i => Classical.choice (cert i)
  let C := Finset.univ.image D.region
  have mem (A) : A ∈ C ↔ ∃ i, D.region i = A := by
    simp only [C,Finset.mem_image,Finset.mem_univ,true_and]
  have hex (A) (a : A ∈ C) :
      IsCompact A ∧ Convex ℝ A ∧ Nonempty (FacePoset A ≃o FacePoset CubeExample.cube) := by
    obtain ⟨i,rfl⟩ := (mem A).mp a
    exact (hexCell_iff_unitCube _).mp ⟨(P i).cell,rfl⟩
  have waist_face (i) : Facet (D.region i) D.waist := by
    rw [← D.bottom i]
    exact (P i).side_facet 5
  have dif : D.region 0 ≠ D.region 1 := by
    intro e
    apply (waist_face 0).1.2.1
    rw [← meet,e,inter_self]
  have inj : Function.Injective D.region := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ => rfl
    · exact fun h => (dif h).elim
    · exact fun h => (dif h.symm).elim
    · exact fun _ => rfl
  refine ⟨C,⟨fun A a => (hex _ a).1,fun A a => (hex _ a).2.1,
    fun A a => (hex _ a).2.2,?_,?_,?_⟩,?_⟩
  · intro x
    rw [cover]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨_,(mem _).mpr ⟨i,rfl⟩,h⟩
    · rintro ⟨A,a,h⟩
      obtain ⟨i,rfl⟩ := (mem _).mp a
      exact ⟨i,h⟩
  · intro A a T t
    obtain ⟨i,rfl⟩ := (mem A).mp a
    obtain ⟨j,rfl⟩ := (mem T).mp t
    by_cases e : i = j
    · rw [e,inter_self]
    have both : D.region i ∩ D.region j = D.waist := by
      rcases (by decide : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
        i j e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact meet
      exact (inter_comm _ _).trans meet
    rw [both]
    exact (waist_face i).1.2.2.2
  · intro S
    constructor
    · rintro ⟨⟨A,a,f⟩,bd⟩
      obtain ⟨i,rfl⟩ := (mem _).mp a
      obtain ⟨k,rfl⟩ := ((P i).facet_iff _).mp f
      by_cases e : k = 5
      · rw [e,D.bottom] at bd
        exact (D.hidden bd).elim
      exact ⟨_,D.listed _,D.sides i k e⟩
    · rintro ⟨w,b,rfl⟩
      obtain ⟨p,rfl⟩ := (D.faces _).mp b
      obtain ⟨i,k,ne,rfl⟩ := exhaustive p
      refine ⟨⟨_,(mem _).mpr ⟨i,rfl⟩,?_⟩,fun x hx =>
        (D.input.2.1.skin x).mpr ⟨_,b,hx⟩⟩
      change Facet (D.region i) (body (D.face (address i k)))
      rw [← D.sides i k ne]
      exact (P i).side_facet k
  · unfold C
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

end Layout

end PolyHex.Prescribed.Unnumbered.Lift.Belt
