import BoundaryAlgorithm
import TetEncoding

namespace PolyHex.Prescribed.Unnumbered.UnitTest
open Cubical Set CubeExample

def label : Corner ≃ Fin 8 where
  toFun p := match p with
    | (false,false,false) => 0
    | (false,false,true) => 1
    | (false,true,false) => 2
    | (false,true,true) => 3
    | (true,false,false) => 4
    | (true,false,true) => 5
    | (true,true,false) => 6
    | (true,true,true) => 7
  invFun := ![(false,false,false),(false,false,true),(false,true,false),(false,true,true),
    (true,false,false),(true,false,true),(true,true,false),(true,true,true)]
  left_inv := by intro x; revert x; decide
  right_inv := by intro i; revert i; decide

def unitInput : HexInput where
  nv := 8
  nf := 6
  point i j := if (![ (label.symm i).1, (label.symm i).2.1, (label.symm i).2.2 ] j) then 1 else 0
  face := ![![0,2,3,1],![4,6,7,5],![0,4,5,1],![2,6,7,3],![0,4,6,2],![1,5,7,3]]

theorem xyz (i : Fin 8) : unitInput.xyz i = corner (label.symm i) := by
  funext j
  change ((if coords (label.symm i) j then 1 else 0 : ℚ) : ℝ) = val (coords (label.symm i) j)
  simp [val,apply_ite]

theorem loops : unitInput.loop = fun i : Fin 6 => (grid.quad i).v := by
  have h : ∀ i : Fin 6, ∀ j : Fin 4, unitInput.face i j = label (cycle i j) := by decide
  funext i j
  change unitInput.xyz (unitInput.face i j) = corner (cycle i j)
  rw [h,xyz,label.symm_apply_apply]

theorem legal : ∃ B, Represents unitInput cube B := by
  obtain ⟨B,L⟩ := lists_exist grid
  refine ⟨B,CubeExample.domain,L.surface,?_,?_,?_,?_⟩
  · intro i j e
    rw [xyz,xyz] at e
    exact label.symm.injective (corner_injective e)
  · rw [loops]
    exact Lists.injective grid
  · rw [loops]
    exact L
  · change ∀ a : Fin 8, ∃ i : Fin 6, ∃ j : Fin 4, unitInput.face i j = a
    decide

theorem cube_accepted : decideHex unitInput = true := by
  obtain ⟨B,r⟩ := legal
  obtain ⟨C,m,_⟩ := cube40_uniform B r.2.1 (by rw [r.spec.2]; rfl)
    (by rw [r.spec.2]; change 6 ≤ 40; decide)
  exact (decide_hex_correct _ _ _ r).mpr ⟨C,m⟩

end PolyHex.Prescribed.Unnumbered.UnitTest
