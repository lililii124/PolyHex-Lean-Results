import SampleWidths

namespace PolyHex.Prescribed.Unnumbered.RatGeom

variable (w : HexInput)
local notation "b₀" => budget (bitLength w)
variable {x v : Point}

theorem gap_width (h : Vec (17000*b₀) x) (i) :
    Scalar (51720*b₀) (gap (wall w i) x) := by
  have f := wall_width w i
  exact (f.2.sub (f.1.inner h)).widen (by omega)

theorem normal_width (h : Vec (17000*b₀) x) (i) :
    Vec (103800*b₀) (avoid (wall w) x i) := by
  rcases i with i|⟨i,j⟩
  · exact (wall_width w i).1.widen (by omega)
  have a := Vec.scale (gap_width w h i) (wall_width w j).1
  have b := Vec.scale (gap_width w h j) (wall_width w i).1
  exact (a.minus b).widen (by omega)

theorem test_width (h : Vec (17000*b₀) x) {n} (k : n ≤ trials w.nf) (i) :
    Scalar (311406*b₀) (dot (avoid (wall w) x i) (ray n)) :=
  ((normal_width w h i).inner (ray_width w k)).widen (by omega)

theorem time_width (h : Vec (17000*b₀) x) (e : Vec (2*b₀) v) (i) :
    Scalar (52266*b₀) (time (wall w i) x v) :=
  ((gap_width w h i).div ((wall_width w i).1.inner e)).widen (by omega)

theorem hit_width (h : Vec (17000*b₀) x) (e : Vec (2*b₀) v) (i) :
    Vec (69268*b₀) (x + time (wall w i) x v • v) :=
  (h.plus (Vec.scale (time_width w h e i) e)).widen (by omega)

theorem evaluation_width (h : Vec (69268*b₀) x) (i) :
    Scalar (208344*b₀) ((wall w i).value x) :=
  ((wall_width w i).1.inner h).widen (by omega)

/-- Includes the two cross products of integers needed to compare any
two rational entries. This is a bound on representation size, not an
estimate of the number of calls to the arithmetic unit. -/
def width (l : ℕ) := 1000000 * budget l

theorem compare_width {p q : ℚ} (u : Scalar (311406*b₀) p) (d : Scalar (311406*b₀) q) :
    Scalar (width (bitLength w)) (p-q) :=
  (u.sub d).widen (by unfold width; omega)

end PolyHex.Prescribed.Unnumbered.RatGeom
