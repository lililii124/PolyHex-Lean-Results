import SupportTest
import CubeInput

namespace PolyHex.Prescribed.Unnumbered

/-- Optional early exit, without a convexity promise. -/
def quickHex (w : HexInput) : Bool :=
  if RatGeom.supports w then w.nf % 2 == 0 else decideHex w

theorem quick_correct (w : HexInput) (K B) (h : Represents w K B) :
    quickHex w = true ↔ ∃ C, Mesh K B C := by
  unfold quickHex
  split
  · rename_i yes
    obtain ⟨q,Q,l⟩ := h.2.1.grid
    obtain ⟨N⟩ := RatGeom.naming h l
    exact checkRadial_iff h (convex_kernel h.1 (N.convex h.1 yes))
  · exact decide_hex_correct w K B h

theorem quick_agrees (w : HexInput) (h : ValidInput w) : quickHex w = decideHex w := by
  obtain ⟨K,B,r⟩ := h
  exact Bool.eq_iff_iff.mpr ((quick_correct w K B r).trans (decide_hex_correct w K B r).symm)

theorem quick_cube : quickHex UnitTest.unitInput = true := by
  obtain ⟨B,h⟩ := UnitTest.legal
  rw [quick_agrees _ ⟨_,B,h⟩]
  exact UnitTest.cube_accepted

end PolyHex.Prescribed.Unnumbered
