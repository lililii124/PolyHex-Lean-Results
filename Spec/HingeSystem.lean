import LiftCertificate

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {c : Coefficients C}

/-- Only ordered pairs sharing a full facet are compared. The inequalities
retain both directions on that facet and are strict at the other corners. -/
structure FacetSystem (B : Finset Tuple) (c : Coefficients C) : Prop where
  le : ∀ A D : ↥C, (Facet A.val (A.val ∩ D.val) ∨ Facet D.val (D.val ∩ A.val)) →
    ∀ x ∈ D.val.extremePoints ℝ, c.eval A x ≤ c.eval D x
  lt : ∀ A D : ↥C, Facet A.val (A.val ∩ D.val) →
    ∀ x ∈ D.val.extremePoints ℝ, x ∉ A.val → c.eval A x < c.eval D x
  zero : ∀ v ∈ B, ∃ A : ↥C, body v ⊆ A.val ∧ ∀ j, c.eval A (v j) = 0

theorem VertexSystem.neighbors (p : VertexSystem B c) (m : Mesh K B C) : FacetSystem B c := by
  refine ⟨fun A D _ => p.le A D,fun A D _ => p.lt A D,?_⟩
  intro v hv
  obtain ⟨⟨A,h,face⟩,_⟩ := (m.skin _).mpr ⟨v,hv,rfl⟩
  have sub := face.1.2.2.2.1
  exact ⟨⟨A,h⟩,sub,fun j => p.zero v hv j _ (sub (subset_convexHull ℝ _ (mem_range_self _)))⟩

end PolyHex.Prescribed.Unnumbered.Lift
