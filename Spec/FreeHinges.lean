import CoherentMesh
import HingeChecks

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {L : ↥C → X → ℝ}

/-- On each shared facet the two forms agree. On the far side the larger form
    is the one attached to the cell occupying that side. -/
structure Rise (L : ↥C → X → ℝ) : Prop where
  aff : ∀ A, Aff (L A)
  along : ∀ A D : ↥C, Facet A.val (A.val ∩ D.val) →
    ∀ x ∈ A.val ∩ D.val, L A x = L D x
  strict : ∀ A D : ↥C, Facet A.val (A.val ∩ D.val) →
    ∀ x ∈ D.val, x ∉ A.val → L A x < L D x

namespace Across

/-- Deleting the unordered contact disconnects its endpoints. -/
def Bridge (A D : ↥C) : Prop :=
  ∃ side : ↥C → Bool, side A = false ∧ side D = true ∧
    ∀ U V : ↥C, Facet U.val (U.val ∩ V.val) → side U ≠ side V →
      (U = A ∧ V = D) ∨ (U = D ∧ V = A)

def Forest (C : Finset (Set X)) : Prop :=
  ∀ A D : ↥C, Facet A.val (A.val ∩ D.val) → Bridge A D

abbrev FreeRow (C : Finset (Set X)) := Joint C × Bool × Corner

def FreeTest (g : Geometry B C) (c : Coefficients C) (i : FreeRow C) :=
  Test g c (.inl i)

end Across

end PolyHex.Prescribed.Unnumbered.Lift
