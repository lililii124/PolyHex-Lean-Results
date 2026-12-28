import RationalGeometry
import CutGrid

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open PlaneCut Set Cubical

theorem transverse {a : X} (h : a ≠ 0) : ∃ u : X, cross u a ≠ 0 := by
  by_contra! no
  have x := no ![1,0,0]
  have y := no ![0,1,0]
  apply h
  funext j
  fin_cases j
  · simpa [cross] using congrFun y 2
  · simpa [cross] using congrFun x 2
  · simpa [cross] using congrFun y 0

variable {I : Type} [Fintype I] (w : I → Wall)

theorem detected {s : I → Bool} {x : X}
    (h : x ∈ (cell (fun i => (w i).linear) (fun i => (w i).offset) s).extremePoints ℝ)
    (v : X) (nz : v ≠ 0) : ∃ i, (w i).linear x = (w i).offset ∧ (w i).linear v ≠ 0 := by
  by_contra! no
  have eq : x+v = x := by
    apply RationalVertex.unique h
    intro i hi
    change (w i).linear x = (w i).offset at hi
    change (w i).linear (x+v) = (w i).offset
    rw [map_add,no i hi,add_zero,hi]
  exact nz (add_left_cancel (eq.trans (add_zero x).symm))

theorem vertex {s : I → Bool} {x : X}
    (h : x ∈ (cell (fun i => (w i).linear) (fun i => (w i).offset) s).extremePoints ℝ) :
    ∃ i j k, cast (Wall.solve (w i) (w j) (w k)) = x := by
  obtain ⟨i,a,f⟩ := detected w h 1 one_ne_zero
  have nz : cast (w i).n ≠ 0 := by
    intro e
    apply f
    change dot (cast (w i).n) 1 = 0
    rw [e]
    simp [dot]
  obtain ⟨u,t⟩ := transverse nz
  obtain ⟨j,b,g⟩ := detected w h _ t
  have nz' : cross (cast (w i).n) (cast (w j).n) ≠ 0 := by
    intro e
    apply g
    change dot (cast (w j).n) (cross u (cast (w i).n)) = 0
    rw [symmetric]
    change triple u (cast (w i).n) (cast (w j).n) = 0
    rw [rotate,triple,e]
    simp [dot]
  obtain ⟨k,c,r⟩ := detected w h _ nz'
  refine ⟨i,j,k,Wall.solve_spec _ _ _ x a b c ?_⟩
  rw [triple,symmetric]
  exact r

end PolyHex.Prescribed.Unnumbered.RatGeom
