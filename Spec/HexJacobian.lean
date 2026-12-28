import BoundaryTools
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace SJ
noncomputable section
open CubeExample (cube corner coords)

def blend (s a b : ℝ) := (1-s)*a + s*b

def trilinear (p : Corner → X) (x : X) : X := fun j =>
  blend (x 2)
    (blend (x 1)
      (blend (x 0) (p (false,false,false) j) (p (true,false,false) j))
      (blend (x 0) (p (false,true,false) j) (p (true,true,false) j)))
    (blend (x 1)
      (blend (x 0) (p (false,false,true) j) (p (true,false,true) j))
      (blend (x 0) (p (false,true,true) j) (p (true,true,true) j)))

def column (p : Corner → X) (x : X) (j : Fin 3) : X :=
  trilinear p (Function.update x j 1) - trilinear p (Function.update x j 0)

def det (a b c : X) : ℝ := a 0 * (b 1*c 2 - b 2*c 1) -
  b 0 * (a 1*c 2 - a 2*c 1) + c 0 * (a 1*b 2 - a 2*b 1)
def len (a : X) := Real.sqrt ((a 0)^2 + (a 1)^2 + (a 2)^2)
def jac (p : Corner → X) (x : X) := det (column p x 0) (column p x 1) (column p x 2)
def denom (p : Corner → X) (x : X) := len (column p x 0) * len (column p x 1) * len (column p x 2)
def scaled (p : Corner → X) (x : X) := jac p x / denom p x
def Oriented (p : Corner → X) := 0 < jac p 0

def Good (C : Finset (Set X)) (r : ℝ) : Prop :=
  ∀ A ∈ C, ∃ c : HexCell, c.body = A ∧ Oriented c.corner ∧
    ∀ u ∈ cube, r ≤ scaled c.corner u

def PositiveTarget : Prop :=
  ∀ c : HexCell, Oriented c.corner → ∀ x ∈ cube,
    0 < jac c.corner x ∧ ∀ j, 0 < len (column c.corner x j)

def SharpTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K B, Domain K ∧ Surface K B ∧ Convex ℝ K ∧
    SimplyConnectedSpace ↥K ∧ B.card = 6 ∧ (∃ C, Mesh K B C) ∧
    ∀ C, Mesh K B C → ∃ A ∈ C, ∀ c : HexCell, c.body = A →
      ∃ x ∈ cube, scaled c.corner x < ε

def Diameter (K : Set X) (D : ℝ) : Prop :=
  (∀ x ∈ K, ∀ y ∈ K, len (x-y) ≤ D) ∧ ∃ x ∈ K, ∃ y ∈ K, len (x-y) = D

def Regular (η : ℝ) (K : Set X) (B : Finset Tuple) : Prop :=
  Domain K ∧ Surface K B ∧ Convex ℝ K ∧ B.card % 2 = 0 ∧ ∃ D : ℝ, 0 < D ∧ Diameter K D ∧
  ∃ o ∈ interior K, ∀ f ∈ B, ∀ j : Fin 4,
    η * D^3 ≤ |det (f j - o) (f (j+1) - o) (f (j+2) - o)|

def RegularTarget : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ r : ℝ, 0 < r ∧ ∃ b : ℕ, ∀ K B, Regular η K B →
    ∃ C, Mesh K B C ∧ C.card ≤ b * B.card ∧ Good C r
end
end SJ
end PolyHex.Prescribed.Unnumbered
