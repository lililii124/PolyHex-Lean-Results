import HexInput

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Cubical Set

abbrev Point := Fin 3 → ℚ

section
variable {R : Type} [CommRing R]

def dot (x y : Fin 3 → R) := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

def cross (x y : Fin 3 → R) : Fin 3 → R :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

def triple (x y z : Fin 3 → R) := dot (cross x y) z

theorem rotate (x y z : Fin 3 → R) : triple x y z = triple y z x := by
  simp [triple,dot,cross]
  ring

theorem symmetric (x y : Fin 3 → R) : dot x y = dot y x := by unfold dot; ring

theorem perpendicular (x y : Fin 3 → R) : dot (cross x y) x = 0 := by
  simp [dot,cross]
  ring

theorem orthogonal (x y : Fin 3 → R) : dot (cross x y) y = 0 := by
  simp [dot,cross]
  ring

theorem reconstruction (x y z p : Fin 3 → R) :
    dot x p • cross y z + dot y p • cross z x + dot z p • cross x y =
      triple x y z • p := by
  funext i
  fin_cases i <;> simp [triple,cross,dot] <;> ring

theorem expansion (x y z p : Fin 3 → R) :
    dot (cross y z) p • x + dot (cross z x) p • y + dot (cross x y) p • z =
      triple x y z • p := by
  funext i
  fin_cases i <;> simp [triple,cross,dot] <;> ring

def form (x : Fin 3 → R) : (Fin 3 → R) →ₗ[R] R where
  toFun := dot x
  map_add' a b := by simp [dot]; ring
  map_smul' a b := by simp [dot]; ring

end

noncomputable def cast (x : Point) : X := fun i => (x i : ℝ)

@[simp] theorem cast_dot (x y : Point) : ((dot x y : ℚ) : ℝ) = dot (cast x) (cast y) := by
  simp [dot,cast]

@[simp] theorem cast_cross (x y : Point) :
    cast (cross x y) = cross (cast x) (cast y) := by
  funext i
  fin_cases i <;> simp [cross,cast]

@[simp] theorem cast_triple (x y z : Point) :
    ((triple x y z : ℚ) : ℝ) = triple (cast x) (cast y) (cast z) := by
  simp [triple]

@[simp] theorem cast_zero : cast 0 = 0 := by funext i; simp [cast]
@[simp] theorem cast_add (x y : Point) : cast (x+y) = cast x + cast y := by
  funext i; simp [cast]
@[simp] theorem cast_sub (x y : Point) : cast (x-y) = cast x - cast y := by
  funext i; simp [cast]
@[simp] theorem cast_smul (a : ℚ) (x : Point) : cast (a • x) = (a : ℝ) • cast x := by
  funext i; simp [cast]

theorem injective : Function.Injective cast :=
  fun _ _ h => funext fun i => Rat.cast_injective (congrFun h i)

structure Wall where
  n : Point
  d : ℚ

namespace Wall

def value (w : Wall) (x : Point) := dot w.n x
noncomputable def linear (w : Wall) : X →ₗ[ℝ] ℝ := form (cast w.n)
noncomputable def offset (w : Wall) : ℝ := w.d

theorem value_cast (w : Wall) (x : Point) : w.linear (cast x) = (w.value x : ℝ) :=
  (cast_dot w.n x).symm

def solve (a b c : Wall) : Point :=
  (triple a.n b.n c.n)⁻¹ •
    (a.d • cross b.n c.n + b.d • cross c.n a.n + c.d • cross a.n b.n)

theorem solve_spec (a b c : Wall) (p : X) (x : a.linear p = a.offset)
    (y : b.linear p = b.offset) (z : c.linear p = c.offset)
    (d : triple (cast a.n) (cast b.n) (cast c.n) ≠ 0) : cast (solve a b c) = p := by
  simp only [solve,cast_smul,cast_add,cast_cross,Rat.cast_inv,cast_triple]
  unfold offset at x y z
  rw [← x,← y,← z]
  exact (congrArg ((triple (cast a.n) (cast b.n) (cast c.n))⁻¹ • ·)
    (reconstruction (cast a.n) (cast b.n) (cast c.n) p)).trans (inv_smul_smul₀ d p)

end Wall
end PolyHex.Prescribed.Unnumbered.RatGeom
