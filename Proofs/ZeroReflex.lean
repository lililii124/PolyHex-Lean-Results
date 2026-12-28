import ConvexOffCorners
import FiniteExceptions
import ReducedConsequences

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem reflex_zero_iff_convex (d : Domain K) (s : Surface K B) :
    reflexCount K B = 0 ↔ Convex ℝ K :=
  ⟨fun z => Unbent.convex_of_finite d (Unbent.finite_bad d s z),fun c => convex_reflex_count c B⟩

theorem zero_reflex_tets (d : Domain K) (s : Surface K B) (z : reflexCount K B = 0)
    (δ : Tuple → Bool) : ∃ T, Triangulation K B δ T ∧ T.card = 2 * B.card :=
  kernel_tets d s (convex_kernel d ((reflex_zero_iff_convex d s).mp z)) δ

theorem zero_reflex_hex (d : Domain K) (s : Surface K B) (z : reflexCount K B = 0)
    (even : B.card % 2 = 0) : ∃ C, Mesh K B C ∧ C.card = 16108 * B.card :=
  strict_kernel_count d s (convex_kernel d ((reflex_zero_iff_convex d s).mp z)) even

end PolyHex.Prescribed.Unnumbered
