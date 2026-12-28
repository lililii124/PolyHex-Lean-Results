import SphereEnclosure
import BallReduction

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem Sphere.ball_iff (s : Sphere B) (e : B.card % 2 = 0) :
    (∃ K, Domain K ∧ Surface K B ∧ Ball K ∧ ∃ C, Mesh K B C) ↔ Ball (enclosed B) := by
  rw [boundary_iff s e]
  constructor
  · rintro ⟨K,b,h⟩
    rw [s.enclosed_eq b.domain.compact b.domain.solid h]
    exact b
  exact fun b => ⟨_,b,Set.ext fun x => s.puncturable.2.skin x⟩

theorem embedded_ball_iff : EmbeddedTarget ↔
    ∀ B, Sphere B → B.card % 2 = 0 → Ball (enclosed B) :=
  ⟨fun f B s e => (s.ball_iff e).mp (f B s e),
    fun f B s e => (s.ball_iff e).mpr (f B s e)⟩

end PolyHex.Prescribed.Unnumbered.PL
