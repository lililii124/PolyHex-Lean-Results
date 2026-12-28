import QualityObstruction
import LiftVertices
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace SJ
noncomputable section
open CubeExample (cube corner grid)

theorem cube_diameter : Diameter cube (Real.sqrt 3) := by
  constructor
  · intro x hx y hy
    have bd (i) : (x i - y i)^2 ≤ 1 := by
      have a : 0 ≤ x i := hx.1 i
      have b : x i ≤ 1 := hx.2 i
      have c : 0 ≤ y i := hy.1 i
      have e : y i ≤ 1 := hy.2 i
      nlinarith [mul_nonneg (sub_nonneg.mpr (show x i-y i ≤ 1 by linarith))
        (show 0 ≤ 1+(x i-y i) by linarith)]
    apply Real.sqrt_le_sqrt
    simp only [Pi.sub_apply]
    linarith [bd 0,bd 1,bd 2]
  · refine ⟨0,left_mem_Icc.mpr zero_le_one,1,right_mem_Icc.mpr zero_le_one,?_⟩
    norm_num [len]

set_option maxHeartbeats 2400000 in
theorem regular_cube {η : ℝ} (small : η ≤ 1/12) (L : Lists grid B) : Regular η cube B := by
  refine ⟨CubeExample.domain,L.surface,CubeExample.cube_convex,by rw [L.card],_,
    Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3),cube_diameter,_,CubeExample.center_interior,?_⟩
  intro f hf j
  obtain ⟨i,rfl⟩ := (L f).mp hf
  have vol : η * (Real.sqrt 3)^3 ≤ 1/2 := by
    have sq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have nn := Real.sqrt_nonneg 3
    have b : Real.sqrt 3 ≤ 2 := by nlinarith
    rw [pow_succ,sq]
    nlinarith
  apply vol.trans
  change (1/2:ℝ) ≤ |det (corner (CubeExample.cycle i j) - _) (corner (CubeExample.cycle i (j+1)) - _)
    (corner (CubeExample.cycle i (j+2)) - _)|
  have run : ∀ k : Fin 4, (k = 0 ∧ k+1 = 1 ∧ k+2 = 2) ∨ (k = 1 ∧ k+1 = 2 ∧ k+2 = 3) ∨
      (k = 2 ∧ k+1 = 3 ∧ k+2 = 0) ∨ (k = 3 ∧ k+1 = 0 ∧ k+2 = 1) := by decide
  rcases run j with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rw [b,c,a] <;> fin_cases i <;>
    norm_num [det,corner,CubeExample.val,CubeExample.coords,CubeExample.cycle,abs_div,
      abs_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem cube_map (x : X) : trilinear corner x = x := by
  funext j
  fin_cases j <;> simp [trilinear,corner,CubeExample.val,CubeExample.coords,blend] <;> ring

theorem cube_jac (x : X) : jac corner x = 1 ∧ denom corner x = 1 := by
  norm_num [jac,column,cube_map,Function.update,det,denom,len,
    show (2:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 2 by decide,
    show (2:Fin 3) ≠ 0 by decide,show (0:Fin 3) ≠ 2 by decide]

theorem regular_nonempty {η : ℝ} (pos : 0 < η) (small : η ≤ 1/12) :
    ∃ K B, Regular η K B ∧ 0 < η ∧ ∃ C, Mesh K B C ∧ C.card = 1 ∧ Good C 1 := by
  classical
  obtain ⟨B,L⟩ := lists_exist grid
  have real : Lift.TrueFacets cube B := by
    intro S
    rw [L.match_face,CubeExample.facet_iff]
    exact exists_congr fun f => by
      change CubeExample.side f = S ↔ S = (CubeExample.quad f).body
      rw [CubeExample.quad_body,eq_comm]
  have data := (hexCell_iff_unitCube cube).mp ⟨CubeExample.cell,rfl⟩
  refine ⟨cube,B,regular_cube small L,pos,{cube},?_,Finset.card_singleton _,?_⟩
  · constructor
    · simpa only [Finset.mem_singleton,forall_eq] using data.1
    · simpa only [Finset.mem_singleton,forall_eq] using data.2.1
    · simpa only [Finset.mem_singleton,forall_eq] using data.2.2
    · intro x
      simp
    · intro A a D b
      rw [Finset.mem_singleton] at a b
      rw [a,b,inter_self]
    · intro S
      rw [← real]
      simp only [Finset.mem_singleton,exists_eq_left]
      refine and_iff_left_of_imp (fun f x hx => ?_)
      exact ⟨subset_closure (f.1.2.2.2.1 hx),fun hit =>
        f.1.2.1 (FacetGeometry.extreme_interior f.1.2.2.2 hit hx)⟩
  · intro A a
    refine ⟨CubeExample.cell,(Finset.mem_singleton.mp a).symm,?_,?_⟩
    · change 0 < jac corner _
      rw [(cube_jac _).1]
      exact zero_lt_one
    · intro x _
      change 1 ≤ scaled corner x
      rw [scaled,(cube_jac _).1,(cube_jac _).2,div_one]

theorem regular_size {η} (a : Regular η K B) :
    ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card := by
  obtain ⟨d,s,cv,e,_⟩ := a
  obtain ⟨C,m,b,_⟩ := kernel_even_bound d s (convex_kernel d cv) e
  exact ⟨C,m,b⟩

end
end SJ
end PolyHex.Prescribed.Unnumbered
