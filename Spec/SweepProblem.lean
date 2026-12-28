import ReflexEdges
import Refinement

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical

/-- The initial tetrahedra may split each fixed boundary triangle. Each trace
is a face of the individual tetrahedron, so no trace crosses a prescribed seam. -/
def RefinedBudget : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∀ K B, Domain K → Surface K B →
    ∃ q, ∃ Q : Grid K B.card q, Lists Q B ∧
      ∃ (diag : Fin B.card → Bool) (T : ℕ), Nonempty (Refined Q diag T) ∧
        T ≤ a * (B.card + reflexCount K B ^ 2)

end PolyHex.Prescribed.Unnumbered
