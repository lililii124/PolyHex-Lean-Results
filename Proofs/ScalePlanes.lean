import SharedPlane
import AffineBoundary

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {f g : X → ℝ}

theorem Aff.times (a : Aff f) (r : ℝ) : Aff (fun x => r * f x) := by
  refine ⟨continuous_const.mul a.1,?_⟩
  intro x y i j sum
  dsimp only
  rw [a.2 _ _ _ _ sum]
  ring

namespace Across

/-- The difference of two forms that coincide on a common facet is
proportional to the signed equation of that facet. The sign of the
multiplier is fixed by one evaluation on either side. -/
theorem quad_scale (q : Quad) (a : Aff f) (b : Aff g)
    (z₁ : ∀ x ∈ q.body, f x = 0) (z₂ : ∀ x ∈ q.body, g x = 0)
    {p : X} (fp : 0 < f p) (gp : 0 < g p) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, g x = t * f x := by
  obtain ⟨z,h,k⟩ := q.diagonals
  have mem := q.convex.openSegment_subset (q.corners 0).1 (q.corners 2).1 h
  obtain ⟨F,r,u⟩ := affine_row a
  obtain ⟨G,s,v⟩ := affine_row b
  have ef (x) : F (x-z) = f x := by
    have m := z₁ z mem
    rw [u] at m
    rw [map_sub,u]
    linarith
  have eg (x) : G (x-z) = g x := by
    have m := z₂ z mem
    rw [v] at m
    rw [map_sub,v]
    linarith
  let w := QuadWedge.directions q z
  have ker : Submodule.span ℝ (range w) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases i
    · exact (ef _).trans (z₁ _ (q.corners 0).1)
    · exact (ef _).trans (z₁ _ (q.corners 1).1)
  have out : p-z ∉ Submodule.span ℝ (range w) :=
    fun m => fp.ne' ((ef p).symm.trans (LinearMap.mem_ker.mp (ker m)))
  have ind := (QuadWedge.independent q z h).fin_cons out
  let D := basisOfLinearIndependentOfCardEqFinrank ind (Module.finrank_pi ℝ (ι := Fin 3)).symm
  have de : ⇑D = Fin.cons (α := fun _ : Fin 3 => X) (p-z) w :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let t := g p / f p
  have eq : G = t • F := by
    apply D.ext
    intro i
    rw [de,LinearMap.smul_apply,smul_eq_mul]
    have zero (j) : G (q.v j-z) = t * F (q.v j-z) := by
      rw [ef,eg,z₁ _ (q.corners j).1,z₂ _ (q.corners j).1,mul_zero]
    fin_cases i
    · change G (p-z) = t * F (p-z)
      rw [ef,eg]
      exact (div_mul_cancel₀ _ fp.ne').symm
    · exact zero 0
    · exact zero 1
  refine ⟨t,div_pos gp fp,fun x => ?_⟩
  rw [← eg,eq,LinearMap.smul_apply,smul_eq_mul,ef]

theorem strict_on_side (m : Mesh K B C) {A D : ↥C}
    (e : Facet A.val (A.val ∩ D.val)) (u : Aff f) (v : Aff g)
    (onFace : ∀ x ∈ A.val ∩ D.val, f x = g x)
    {y : X} (dy : y ∈ D.val) (h : f y < g y) :
    ∀ x ∈ D.val, x ∉ A.val → f x < g x := by
  obtain ⟨p,a,z,_,pos⟩ := plane m e
  obtain ⟨q,r⟩ := quadrilateral m A e
  have n : y ∉ A.val := fun k => h.ne (onFace y ⟨k,dy⟩)
  obtain ⟨t,ht,eq⟩ := quad_scale q a (v.minus u)
    (fun x b => z _ (r.subset b)) (fun x b => sub_eq_zero.mpr (onFace _ (r.subset b)).symm)
    (pos y dy n) (sub_pos.mpr h)
  intro x hx nx
  apply sub_pos.mp
  exact (eq x).symm ▸ mul_pos ht (pos x hx nx)

end Across
end PolyHex.Prescribed.Unnumbered.Lift
