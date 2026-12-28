import TriangleNormal

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Set Cubical

theorem signs {u v : X} (nz : cross u v ≠ 0) (p : X) :
    let n := cross u v
    let B := form (cross v n)
    let C := form (cross n u)
    let D := dot n n
    (∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s ≤ 1 ∧ p = r • u + s • v) ↔
      form n p = 0 ∧ 0 ≤ B p ∧ 0 ≤ C p ∧ B p + C p ≤ D := by
  let n := cross u v
  let B := form (cross v n)
  let C := form (cross n u)
  let D := dot n n
  have pos : 0 < D := dot_pos nz
  have bu : B u = D := (rotate u v n).symm
  have bv : B v = 0 := perpendicular v n
  have cu : C u = 0 := orthogonal n u
  have cv : C v = D := rotate n u v
  have nu : form n u = 0 := perpendicular u v
  have nv : form n v = 0 := orthogonal u v
  change _ ↔ form n p = 0 ∧ 0 ≤ B p ∧ 0 ≤ C p ∧ B p + C p ≤ D
  constructor
  · rintro ⟨r,s,a,b,h,rfl⟩
    simp only [map_add,map_smul,smul_eq_mul,bu,bv,cu,cv,nu,nv,mul_zero,zero_add,add_zero]
    exact ⟨trivial,mul_nonneg a pos.le,mul_nonneg b pos.le,
      by rw [← add_mul]; exact mul_le_of_le_one_left pos.le h⟩
  · rintro ⟨a,b,c,d⟩
    refine ⟨B p / D,C p / D,div_nonneg b pos.le,div_nonneg c pos.le,?_,?_⟩
    · rw [← add_div,div_le_iff₀ pos,one_mul]
      exact d
    · have eq : B p • u + C p • v + form n p • n = D • p := expansion u v n p
      rw [a,zero_smul,add_zero] at eq
      rw [div_eq_inv_mul,div_eq_inv_mul,← smul_smul,← smul_smul,← smul_add,eq,
        inv_smul_smul₀ pos.ne']

def through (a d : Point) (s : ℚ) : Wall := ⟨d,dot d a-s⟩

def walls (p : Fin 3 → Point) : Fin 4 → Wall :=
  let u := p 1 - p 0
  let v := p 2 - p 0
  let n := cross u v
  let b := cross v n
  let c := cross n u
  ![through (p 0) n 0,through (p 0) b 0,through (p 0) c 0,through (p 0) (0-(b+c)) (dot n n)]

theorem through_test (a d : Point) (s : ℚ) (x : X) :
    (through a d s).linear x - (through a d s).offset =
      form (cast d) (x - cast a) + (s : ℝ) := by
  rw [map_sub]
  change dot (cast d) x - ((dot d a-s : ℚ) : ℝ) = dot (cast d) x - dot (cast d) (cast a) + _
  rw [Rat.cast_sub,cast_dot]
  ring

theorem through_nonzero (a d : Point) (s : ℚ) {x : X}
    (h : form (cast d) x ≠ 0) : (through a d s).linear ≠ 0 := by
  intro e
  apply h
  change (through a d s).linear x = 0
  rw [e,LinearMap.zero_apply]

end PolyHex.Prescribed.Unnumbered.RatGeom
