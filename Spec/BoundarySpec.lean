import BoundaryJoint
import KernelMarks
import KernelStart
import CubeDomain
import CubePrescribed

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

abbrev RingVertex := Fin 3 × Fin 4
abbrev Panel := Fin 2 ⊕ (Fin 2 × Fin 4)
abbrev Reading := Fin 4 × Bool

/-- Two end caps and two belts of four side faces. -/
def panelVertex : Panel → Fin 4 → RingVertex
  | .inl i, j => (if i = 0 then 0 else 2, j)
  | .inr (i,j), k =>
    (if k.val < 2 then i.castSucc else i.succ, if k = 0 ∨ k = 3 then j else j+1)

def readAt (a : Reading) (j : Fin 4) : Fin 4 :=
  if a.2 then a.1 - j else a.1 + j

def panelTuple (v : RingVertex → X) (r : Panel → Reading) (p : Panel) : Tuple :=
  fun j => v (panelVertex p (readAt (r p) j))

def PanelList (B : Finset Tuple) (v : RingVertex → X) : Prop :=
  Function.Injective v ∧ ∃ r, ∀ w, w ∈ B ↔ ∃ p, panelTuple v r p = w

def Bicuboid (B : Finset Tuple) : Prop := ∃ v, PanelList B v
def WarpedBicuboid (B : Finset Tuple) : Prop :=
  ∃ v, PanelList B v ∧ AffineIndependent ℝ (fun j : Fin 4 => v (1,j))

def EdgeColor (B : Finset Tuple) (c : X → Bool) : Prop :=
  ∀ x y : X, Edge B {x,y} → c x ≠ c y

def Cube40 (B : Finset Tuple) : Prop :=
  Surface CubeExample.cube B ∧ B.card % 2 = 0 ∧ B.card ≤ 40

def CubeUnbounded : Prop :=
  ∀ N : ℕ, ∃ B, Cube40 B ∧ (∃ C, Mesh CubeExample.cube B C) ∧
    ∀ C, Mesh CubeExample.cube B C → C.card > N

def WarpedQuestion : Prop :=
  ∀ K B, Domain K → Surface K B → Convex ℝ K → WarpedBicuboid B →
    ∃ C, Mesh K B C

def RationalWarpedInput : Prop :=
  ∃ K B, Domain K ∧ Surface K B ∧ Convex ℝ K ∧ WarpedBicuboid B ∧ RationalSurface B

def StrictKernelTarget : Prop :=
  ∀ K B, Domain K → Surface K B → HasKernel K → B.card % 2 = 0 →
    ∃ C, Mesh K B C ∧ C.card ≤ 16108 * B.card

def CubeLimit (n : ℕ) : Prop :=
  ∀ B, Surface CubeExample.cube B → B.card % 2 = 0 → B.card ≤ 40 →
    ∃ C, Mesh CubeExample.cube B C ∧ C.card ≤ n
end PolyHex.Prescribed.Unnumbered
