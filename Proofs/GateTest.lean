import RayMembership

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Cubical Set Sampling

def compatible (d : Wall) (x y z : Point) : Bool :=
  decide ((d.d ≤ d.value x ∧ d.d ≤ d.value y ∧ d.d ≤ d.value z) ∨
    (d.value x ≤ d.d ∧ d.value y ≤ d.d ∧ d.value z ≤ d.d))

def accepts (w : HexInput) (x y z : Point) : Bool :=
  decide (∃ i, onFace w i x = true ∧ onFace w i y = true ∧ onFace w i z = true) ||
  (decide (∀ i, compatible (wall w i) x y z = true) &&
    inside w ((3:ℚ)⁻¹ • (x+y+z)))

theorem compatible_iff (d : Wall) (x y z : Point) :
    compatible d x y z = true ↔
    Together (d.linear (cast x)) (d.linear (cast y)) (d.linear (cast z)) d.offset := by
  simp only [compatible,decide_eq_true_eq,Together,Wall.value_cast,Wall.offset,Rat.cast_le]

namespace Names
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {w : HexInput}
  (N : Names Q w)

theorem accepts_iff (d : Domain K) (x y z) :
    accepts w x y z = true ↔ Gate N.planes (cast x) (cast y) (cast z) := by
  have a : cast ((3:ℚ)⁻¹ • (x+y+z)) = mean (cast x) (cast y) (cast z) := by
    simp [mean]
  rw [accepts,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    N.inside_iff d,a,Gate]
  apply or_congr
  · constructor
    · rintro ⟨i,g⟩
      obtain ⟨j,rfl⟩ := N.face.surjective i
      exact ⟨j,(N.face_test j x).mp g.1,(N.face_test j y).mp g.2.1,(N.face_test j z).mp g.2.2⟩
    · rintro ⟨j,l,r,t⟩
      exact ⟨_,(N.face_test j x).mpr l,(N.face_test j y).mpr r,(N.face_test j z).mpr t⟩
  · refine and_congr ?_ Iff.rfl
    constructor
    · exact fun h i => (compatible_iff _ _ _ _).mp (h (N.index i))
    · intro h i
      obtain ⟨j,rfl⟩ := N.index.surjective i
      exact (compatible_iff _ _ _ _).mpr (h j)

end Names
end PolyHex.Prescribed.Unnumbered.RatGeom
