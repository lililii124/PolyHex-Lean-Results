import HingeCount

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {c : Coefficients C}

namespace Across

abbrev Row (B : Finset Tuple) (C : Finset (Set X)) :=
  (Joint C × Bool × Corner) ⊕ (↥B × Fin 4)

/-- Select vertices and one incident cell per boundary panel before
choosing any coefficients. -/
structure Geometry (B : Finset Tuple) (C : Finset (Set X)) where
  v : ↥C → Corner → X
  vertices : ∀ A, A.val.extremePoints ℝ = range (v A)
  panel : ↥B → ↥C
  side : ∀ f, body f.val ⊆ (panel f).val

def Test (g : Geometry B C) (c : Coefficients C) : Row B C → Prop
  | .inl (e,true,u) =>
    let A := e.val.1
    let D := e.val.2
    let x := g.v D u
    (x ∈ A.val ∧ c.eval A x ≤ c.eval D x) ∨ (x ∉ A.val ∧ c.eval A x < c.eval D x)
  | .inl (e,false,u) =>
    let A := e.val.1
    let D := e.val.2
    let x := g.v A u
    c.eval D x ≤ c.eval A x
  | .inr (f,j) => c.eval (g.panel f) (f.val j) = 0

end Across

end PolyHex.Prescribed.Unnumbered.Lift
