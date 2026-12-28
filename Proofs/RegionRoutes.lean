import FiniteCut
import CubicBounds
import BoundaryTools

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

/-- Data for routing over a puncturable body. The geometric fields agree
with the original routing construction. No manifold chart is supplied. -/
structure RouteData (t : Compatible Q diag T) where
  domain : Puncturable K
  marking : Marking Q
  selection : Q.Selection
  U : ℕ
  r : Compatible Q diag U
  rational : Q.Rational → t.Rational → r.Rational
  size : U ≤ 8*T + 2*F
  apex : Fin F → X
  peaks : Peaks r univ apex
  routes : peaks.Retained selection
  marks : routes.RouteMarks
  frames : routes.RouteFrames
  openings : marks.Openings frames

end PolyHex.Prescribed.Unnumbered.PL
