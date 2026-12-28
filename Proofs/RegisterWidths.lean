import FractionBounds
import WallFormula

namespace PolyHex.Prescribed.Unnumbered.RatGeom

def Scalar (b : ℕ) (x : ℚ) := ∃ k < b, Fits k x
def Vec (b : ℕ) (x : Point) := ∀ i, Scalar b (x i)
def Plane (b : ℕ) (a : Wall) := Vec b a.n ∧ Scalar b a.d

variable {b c : ℕ} {x y : ℚ} {u v : Point}

namespace Scalar

theorem widen (h : Scalar b x) (e : b ≤ c) : Scalar c x := by
  obtain ⟨k,r,s⟩ := h
  exact ⟨k,r.trans_le e,s⟩

theorem zero (h : 0 < b) : Scalar b 0 := ⟨0,h,Fits.zero _⟩

theorem neg (a : Scalar b x) : Scalar b (-x) := by
  obtain ⟨k,r,s⟩ := a
  exact ⟨k,r,s.neg⟩

theorem inv (a : Scalar b x) : Scalar b x⁻¹ := by
  obtain ⟨k,r,s⟩ := a
  exact ⟨k,r,s.inv⟩

theorem add (a : Scalar b x) (d : Scalar c y) : Scalar (b+c) (x+y) := by
  obtain ⟨k,r,s⟩ := a
  obtain ⟨l,t,e⟩ := d
  exact ⟨k+l+1,by omega,s.add e⟩

theorem mul (a : Scalar b x) (d : Scalar c y) : Scalar (b+c) (x*y) := by
  obtain ⟨k,r,s⟩ := a
  obtain ⟨l,t,e⟩ := d
  exact ⟨k+l,by omega,s.mul e⟩

theorem sub (a : Scalar b x) (d : Scalar c y) : Scalar (b+c) (x-y) :=
  by rw [sub_eq_add_neg]; exact a.add d.neg

theorem div (a : Scalar b x) (d : Scalar c y) : Scalar (b+c) (x/y) := by
  rw [div_eq_mul_inv]
  exact a.mul d.inv

end Scalar

namespace Vec

theorem widen (h : Vec b u) (e : b ≤ c) : Vec c u := fun i => (h i).widen e

theorem zero (h : 0 < b) : Vec b 0 := fun _ => Scalar.zero h

theorem plus (a : Vec b u) (d : Vec c v) : Vec (b+c) (u+v) :=
  fun i => (a i).add (d i)

theorem minus (a : Vec b u) (d : Vec c v) : Vec (b+c) (u-v) :=
  fun i => (a i).sub (d i)

theorem scale (a : Scalar b x) (d : Vec c v) : Vec (b+c) (x • v) :=
  fun i => a.mul (d i)

theorem inner (a : Vec b u) (d : Vec c v) : Scalar (3*(b+c)) (dot u v) :=
  ((((a 0).mul (d 0)).add ((a 1).mul (d 1))).add ((a 2).mul (d 2))).widen (by omega)

theorem outer (a : Vec b u) (d : Vec c v) : Vec (2*(b+c)) (cross u v) := by
  intro i
  have term (j k : Fin 3) : Scalar (2*(b+c)) (u j * v k - u k * v j) :=
    (((a j).mul (d k)).sub ((a k).mul (d j))).widen (by omega)
  fin_cases i
  · exact term 1 2
  · exact term 2 0
  · exact term 0 1

end Vec

theorem Plane.widen {a : Wall} (h : Plane b a) (e : b ≤ c) : Plane c a :=
  ⟨h.1.widen e,h.2.widen e⟩

theorem plane_through {d : ℕ} (a : Vec b u) (f : Vec c v) (s : Scalar d x) :
    Plane (3*(c+b)+d) (through u v x) :=
  ⟨f.widen (by omega),(f.inner a).sub s⟩

theorem plane_width (pos : 0 < b) {p : Fin 3 → Point} (a : ∀ i, Vec b (p i)) (j) :
    Plane (180*b) (walls p j) := by
  have U := (a 1).minus (a 0)
  have V := (a 2).minus (a 0)
  have N := U.outer V
  have B := V.outer N
  have C := N.outer U
  have Z := Scalar.zero pos
  fin_cases j
  · exact (plane_through (a 0) N Z).widen (by omega)
  · exact (plane_through (a 0) B Z).widen (by omega)
  · exact (plane_through (a 0) C Z).widen (by omega)
  · exact (plane_through (a 0) ((Vec.zero pos).minus (B.plus C)) (N.inner N)).widen (by omega)

theorem solve_width {p q r : Wall} (a : Plane b p) (d : Plane b q) (e : Plane b r) :
    Vec (30*b) (Wall.solve p q r) := by
  have coef := ((a.1.outer d.1).inner e.1).inv
  have P := Vec.scale a.2 (d.1.outer e.1)
  have Q := Vec.scale d.2 (e.1.outer a.1)
  have R := Vec.scale e.2 (a.1.outer d.1)
  exact (Vec.scale coef ((P.plus Q).plus R)).widen (by omega)

end PolyHex.Prescribed.Unnumbered.RatGeom
