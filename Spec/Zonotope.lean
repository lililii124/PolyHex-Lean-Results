import CoherentMesh

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ}

abbrev Triple (n : ℕ) := Fin 3 ↪ Fin n
abbrev Params (n : ℕ) := Fin n → ℝ
abbrev Form := X →ₗ[ℝ] ℝ

def bounds (t : Params n) : Prop := ∀ j, t j ∈ Icc (0:ℝ) 1

/-- An arbitrary translate of the sum of n segments in general position.
Every three distinct generators give an invertible coordinate system.
No tiling, direction of lifting, or boundary data is specified. -/
structure Data (n : ℕ) where
  origin : X
  edge : Fin n → X
  first : Triple n
  axes : Triple n → X ≃ₗ[ℝ] X
  basis : ∀ f u, axes f u = ∑ i, u i • edge (f i)

namespace Data
variable (D : Data n)

def point (t : Params n) : X := D.origin + ∑ j, t j • D.edge j
def solid : Set X := {x | ∃ t, bounds t ∧ D.point t = x}

def plane (w : Params n) (f : Triple n) : Form where
  toFun x := ∑ i, (D.axes f).symm x i * w (f i)
  map_add' x y := by simp only [map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

def generic (w : Params n) : Prop := ∀ (f : Triple n) j, j ∉ range f → D.plane w f (D.edge j) ≠ w j

def price (w : Params n) (t : Params n) := ∑ j, t j * w j
def gain (w : Params n) (L : Form) (j : Fin n) := L (D.edge j) - w j
def level (w : Params n) (L : Form) (x : X) :=
  L (x-D.origin) - ∑ j, max (D.gain w L j) 0

def start (w : Params n) (L : Form) (j : Fin n) : ℝ := if 0 < D.gain w L j then 1 else 0
def base (w : Params n) (f : Triple n) := D.point (D.start w (D.plane w f))

def region (w : Params n) (f : Triple n) : Set X :=
  (fun u => D.base w f + D.axes f u) '' CubeExample.cube

end Data
end
end PolyHex.Prescribed.Unnumbered.Lift.Zono
