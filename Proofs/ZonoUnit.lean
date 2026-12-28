import SegmentSum
import ActualPanels

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
open CubeExample (cube)

theorem unit : IsSegmentSum cube 3 ∧ ∃ B, Admissible cube B ∧ B.card = 6 := by
  constructor
  · let Z : SumData 3 := ⟨0,fun i => Pi.single i 1⟩
    have p (u) : Z.point u = u := by
      funext i
      simp only [SumData.point,Z,zero_add,Finset.sum_apply,Pi.smul_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h
        simp [Pi.single_eq_of_ne (Ne.symm h)]
      · simp
    refine ⟨Z,?_⟩
    ext x
    constructor
    · rintro ⟨u,m,rfl⟩
      rw [p]
      exact ⟨fun i => (m i).1,fun i => (m i).2⟩
    exact fun m => ⟨x,fun i => ⟨m.1 i,m.2 i⟩,p x⟩
  obtain ⟨B,h⟩ := lists_exist CubeExample.grid
  exact ⟨B,⟨CubeExample.domain,h.surface,CubeExample.cube_convex,by rw [h.card],
    exact_supports CubeExample.domain h (fun i => (CubeExample.quad_facet i).1.2.2.2)⟩,h.card⟩

end PolyHex.Prescribed.Unnumbered.Lift.Zono
