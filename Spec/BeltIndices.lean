import ActualPanels
import HingeExit

namespace PolyHex.Prescribed.Unnumbered.Lift.Belt
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

structure Layout (K : Set X) (B : Finset Tuple) where
  input : Admissible K B
  v : RingVertex → X
  r : Panel → Reading
  inj : Function.Injective v
  faces : ∀ w, w ∈ B ↔ ∃ p, panelTuple v r p = w

def tip (i : Fin 2) (j : Fin 4) : RingVertex := (if i = 0 then 0 else 2,j)
def mid (j : Fin 4) : RingVertex := (1,j)

def node (i : Fin 2) (u : Corner) : RingVertex :=
  (if u.2.2 then mid else tip i) (HexSupport.index u)

/-- In each half, index 4 is the outside end and index 5 is the waist. -/
def address (i : Fin 2) (f : Fin 6) : Panel :=
  if f = 4 then .inl i else .inr (i,![3,1,0,2,0,0] f)

theorem incident : ∀ x : RingVertex, ∃ p j, panelVertex p j = x := by decide

theorem rings : ∀ x : RingVertex, (∃ j, mid j = x) ∨ ∃ i j, tip i j = x := by decide

theorem opposite : ∀ p : Panel, ∀ i j,
    panelVertex p i = mid 0 → panelVertex p j ≠ mid 2 := by decide

set_option maxHeartbeats 4000000 in
theorem slot : ∀ i f, f ≠ 5 → ∀ u,
    (∃ j, panelVertex (address i f) j = node i u) ↔ HexSupport.On f u := by decide

set_option maxHeartbeats 4000000 in
theorem face_range : ∀ i f, f ≠ 5 → ∀ j, ∃ k,
    node i (CubeExample.cycle f k) = panelVertex (address i f) j := by decide

theorem exhaustive : ∀ p, ∃ i f, f ≠ 5 ∧ address i f = p := by decide

theorem top_row : ∀ u, HexSupport.On 5 u ↔ u.2.2 = true := by decide

theorem rotate : ∀ r : Reading, ∀ j k, readAt r j = k → readAt r (j+2) = k+2 := by decide

theorem partner : ∀ i j, ∃ k t, panelVertex (.inr (i,j)) k = tip i j ∧
    panelVertex (.inr (i,j)) (k+2) = mid (j+1) ∧
    panelVertex (.inr (i,j)) t = tip i (j+1) ∧ panelVertex (.inr (i,j)) (t+2) = mid j := by decide

def Separated (v : RingVertex → X) (L : X →ₗ[ℝ] ℝ) (d : ℝ) :=
  (∀ j, L (v (mid j)) = d) ∧ (∀ j, d < L (v (tip 0 j))) ∧ (∀ j, L (v (tip 1 j)) < d)

end PolyHex.Prescribed.Unnumbered.Lift.Belt
