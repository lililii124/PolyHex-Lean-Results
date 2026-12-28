import BallDomain

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

theorem boundary_iff (s : Sphere B) (even : B.card % 2 = 0) :
    (∃ K, Domain K ∧ Surface K B ∧ Ball K ∧ ∃ C, Mesh K B C) ↔
    ∃ K, Ball K ∧ frontier K = carrier B := by
  constructor
  · rintro ⟨K,_,a,h,_⟩
    exact ⟨K,h,Set.ext (fun x => a.skin x)⟩
  rintro ⟨K,h,e⟩
  obtain ⟨a,fill⟩ := s.for_region h.domain e
  exact ⟨K,h.domain,a,h,fill.mpr even⟩

theorem embedded_iff : EmbeddedTarget ↔
    ∀ B, Sphere B → B.card % 2 = 0 → ∃ K, Ball K ∧ frontier K = carrier B :=
  ⟨fun h B s e => (boundary_iff s e).mp (h B s e),
    fun h B s e => (boundary_iff s e).mpr (h B s e)⟩

end PolyHex.Prescribed.Unnumbered.PL
