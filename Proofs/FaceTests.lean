import InputWalls

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Cubical Set BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {w : HexInput}

def onHalf (t : Fin 3 → Point) (x : Point) : Bool :=
  decide ((∀ j, (walls t j).d ≤ (walls t j).value x) ∧ (walls t 0).value x = (walls t 0).d)

def onFace (w : HexInput) (i : Fin w.nf) (x : Point) : Bool :=
  onHalf (half w i false) x || onHalf (half w i true) x

def boundary (w : HexInput) (x : Point) : Bool := decide (∃ i, onFace w i x = true)

namespace Names
variable (N : Names Q w)

theorem half_test (i : Fin F) (b) (x) :
    onHalf (half w (N.face i) b) x = true ↔ cast x ∈ halfQuad (Q.quad i) false b := by
  have hi : AffineIndependent ℝ (cast ∘ half w (N.face i) b) := by
    rw [N.coordinates]
    exact half_independent _ _ _
  rw [onHalf,decide_eq_true_eq,← half_hull,← N.coordinates,walls_criterion hi]
  simp only [Wall.value_cast,Wall.offset,Rat.cast_le,Rat.cast_inj]

theorem face_test (i : Fin F) (x) :
    onFace w (N.face i) x = true ↔ cast x ∈ (Q.quad i).body := by
  rw [onFace,Bool.or_eq_true,half_test,half_test,← halfQuad_union _ false,mem_union]

include N in
theorem frontier_test (x) : boundary w x = true ↔ cast x ∈ frontier K := by
  rw [boundary,decide_eq_true_eq,Q.skin]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨j,rfl⟩ := N.face.surjective i
    exact ⟨j,(N.face_test j x).mp h⟩
  · rintro ⟨j,h⟩
    exact ⟨_,(N.face_test j x).mpr h⟩

end Names
end PolyHex.Prescribed.Unnumbered.RatGeom
