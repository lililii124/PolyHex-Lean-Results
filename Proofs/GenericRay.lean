import RayChoice
import RayCrossing

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Set Cubical Ray

def gap (a : Wall) (x : Point) := a.d - a.value x

def pairNormal (a b : Wall) (x : Point) := gap a x • b.n - gap b x • a.n

theorem cast_gap (a : Wall) (x : Point) :
    (gap a x : ℝ) = a.offset - a.linear (cast x) := by
  rw [gap,Rat.cast_sub,Wall.value_cast]
  rfl

theorem mix (a b : Wall) (x : Point) (p : X) :
    dot (cast (pairNormal a b x)) p =
      (gap a x : ℝ) * b.linear p - (gap b x : ℝ) * a.linear p := by
  rw [pairNormal,cast_sub,cast_smul,cast_smul]
  change _ = _ * dot (cast b.n) p - _ * dot (cast a.n) p
  simp only [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable {I : Type} [Fintype I] (W : I → Wall) (x : Point)

def avoid : I ⊕ I × I → Point
  | .inl i => (W i).n
  | .inr (i,j) => pairNormal (W i) (W j) x

def aim := direction (avoid W x)

theorem starts : cast (aim W x) 0 = 1 := by
  change ((1:ℚ) : ℝ) = 1
  exact Rat.cast_one

theorem all_points (k) (e : dot (cast (avoid W x k)) (cast (aim W x)) = 0) (p : X) :
    dot (cast (avoid W x k)) p = 0 := by
  have h : dot (avoid W x k) (aim W x) = 0 := by
    apply Rat.cast_injective (α:=ℝ)
    rw [cast_dot,e,Rat.cast_zero]
  rw [detects _ _ h,cast_zero]
  simp [dot]

theorem general (nz : ∀ i, (W i).linear ≠ 0) :
    Ray.Generic (fun i : I => (W i).linear) (fun i : I => (W i).offset) (cast x) (cast (aim W x)) := by
  have nonzero (i) : (W i).linear (cast (aim W x)) ≠ 0 := by
    intro e
    apply nz i
    exact LinearMap.ext (all_points W x (.inl i) e)
  refine ⟨nonzero,?_⟩
  intro t pos i e j h y f
  have calcGap (k) (hit : (W k).linear (atTime (cast x) (cast (aim W x)) t) = (W k).offset) :
      (gap (W k) x : ℝ) = t * (W k).linear (cast (aim W x)) := by
    rw [cast_gap,← hit,atTime,map_add,map_smul,smul_eq_mul,add_sub_cancel_left]
  have bad : dot (cast (avoid W x (.inr (i,j)))) (cast (aim W x)) = 0 := by
    rw [avoid,mix,calcGap i e,calcGap j h]
    ring
  have vanish := all_points W x (.inr (i,j)) bad (y - cast x)
  rw [avoid,mix,map_sub,map_sub,f,← cast_gap,sub_eq_zero] at vanish
  have not_zero : (gap (W j) x : ℝ) ≠ 0 := (calcGap j h).trans_ne (mul_ne_zero pos.ne' (nonzero j))
  have r := mul_left_cancel₀ not_zero ((mul_comm _ _).trans vanish)
  rw [cast_gap] at r
  exact (sub_left_inj.mp r).symm

end PolyHex.Prescribed.Unnumbered.RatGeom
