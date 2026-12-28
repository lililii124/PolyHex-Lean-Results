import EmbeddedSphere

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

/-- Only a map on the standard solid cube is required. Outside the cube
the function is unconstrained. Inverse regularity and ambient extension
are absent from the hypothesis. -/
def BoundByCube (B : Finset Tuple) : Prop :=
  ∃ f : X → X, ContinuousOn f cube ∧ InjOn f cube ∧ FiniteAffine cube f ∧
    f '' frontier cube = carrier B

end PolyHex.Prescribed.Unnumbered.PL
