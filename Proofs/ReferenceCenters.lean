import PositiveVolume
import TurnRoof

namespace PolyHex.Prescribed.Unnumbered.SJ.Volume
open Set Cubical Frame
noncomputable section

/-- In order, the second pyramid frame, the two passages and the two
remaining tetrahedra. The base is read in the order of the second pyramid. -/
def children (v : Fin 5 → X) (u : X) : Fin 5 → FourNodes :=
  ![![v 0,v 1,v 2,u], ![v 0,v 4,v 3,u], ![v 0,u,v 4,v 1],
    ![u,v 4,v 2,v 3], ![u,v 4,v 2,v 1]]

theorem child_cont (i : Fin 5) : Continuous (fun u => children referencePyramid u i) := by
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id

def Centers (U : Set X) := IsCompact U ∧ (interior U).Nonempty ∧ U ⊆ interior Turns.roof ∧
  ∀ u ∈ U, ∀ i, AffineIndependent ℝ (children referencePyramid u i) ∧
    range (children referencePyramid u i) ⊆ Turns.roof

theorem centers : ∃ U, Centers U := by
  let c : X := ![0,0,36]
  let S := interior Turns.roof ∩ ⋂ i, {u | volume (children referencePyramid u i) ≠ 0}
  have op : IsOpen S := isOpen_interior.inter (isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (continuous.comp (child_cont i)) continuous_const)
  have h : c ∈ S := by
    refine ⟨Turns.strict_interior (by norm_num [c]) (by norm_num [c]) (by norm_num [c])
      (by norm_num [c]) (by norm_num [c]),mem_iInter.mpr ?_⟩
    intro i
    change volume (children referencePyramid c i) ≠ 0
    fin_cases i <;> norm_num [volume,det,children,c,referencePyramid]
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op c h
  have pos : 0 < r/2 := half_pos hr
  have inc := (Metric.closedBall_subset_ball (half_lt_self hr)).trans sub
  refine ⟨Metric.closedBall c (r/2),isCompact_closedBall _ _,⟨c,?_⟩,fun _ hu =>
    (inc hu).1,?_⟩
  · exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self pos)
  intro u hu i
  refine ⟨independent (mem_iInter.mp (inc hu).2 i),?_⟩
  have inside : u ∈ Turns.roof := interior_subset (inc hu).1
  have v (k) : referencePyramid k ∈ Turns.roof :=
    subset_convexHull ℝ _ (mem_range_self _)
  rintro _ ⟨j,rfl⟩
  fin_cases i <;> fin_cases j <;> first
    | exact inside | exact v 0 | exact v 1 | exact v 2 | exact v 3 | exact v 4

end
end PolyHex.Prescribed.Unnumbered.SJ.Volume
