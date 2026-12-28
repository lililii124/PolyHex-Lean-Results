import ReflexEdges

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
noncomputable section

/-- Going from w past p, an initial open interval is exterior. -/
def Beyond (K : Set X) (p w : X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0:ℝ) ε, Cone.ray p (p-w) t ∉ K

/-- Only the midpoint of each original reflex edge is tested.
No candidate mesh, triangulation, or global segment test is supplied. -/
def ReflexRays (K : Set X) (B : Finset Tuple) (w : X) : Prop :=
  w ∈ interior K ∧ ∀ x y, Edge B {x,y} → Reflex K {x,y} →
    Beyond K ((1/2:ℝ) • (x+y)) w

end
end PolyHex.Prescribed.Unnumbered
