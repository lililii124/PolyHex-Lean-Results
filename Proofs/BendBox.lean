import PLBall
import WarpedExample

namespace PolyHex.Prescribed.Unnumbered.Bend
open Set Cubical BoundaryQuads
open CubeExample (cube)
noncomputable section

abbrev Z := Fin 3 → ℤ
def half (a : Z) : X := fun i => (a i : ℝ) / 2
def box (a b : Z) := Icc (half a) (half b)
def pick (a b : Z) (u : Corner) : Z := fun i =>
  if CubeExample.coords u i then b i else a i

theorem inject : Function.Injective half := by
  intro a b eq
  ext i
  have h := congrFun eq i
  simp only [half,div_left_inj' (two_ne_zero : (2:ℝ) ≠ 0),Int.cast_inj] at h
  exact h

theorem mono {a b : Z} (h : ∀ i, a i ≤ b i) : half a ≤ half b := by
  intro i
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (h i)) (by norm_num)

def rect (a b : X) : X →ᵃ[ℝ] X where
  toFun := fun x i => a i + (b i - a i) * x i
  linear :=
    { toFun := fun x i => (b i - a i) * x i
      map_add' := fun x y => by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by ext i; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring }
  map_vadd' := by
    intro x y
    ext i
    simp only [vadd_eq_add,Pi.add_apply,LinearMap.coe_mk,AddHom.coe_mk]
    ring

theorem rect_image {a b} (h : a ≤ b) : rect a b '' cube = Icc a b := by
  ext x
  constructor
  · rintro ⟨y,m,rfl⟩
    have bounds (i) : a i ≤ rect a b y i ∧ rect a b y i ≤ b i := by
      change a i ≤ a i + (b i - a i) * y i ∧ a i + (b i - a i) * y i ≤ b i
      have q := sub_nonneg.mpr (h i)
      exact ⟨le_add_of_nonneg_right (mul_nonneg q (m.1 i)),
        by linarith only [mul_le_mul_of_nonneg_left (show y i ≤ 1 from m.2 i) q]⟩
    exact ⟨fun i => (bounds i).1,fun i => (bounds i).2⟩
  intro m
  have h' (i) : ∃ t ∈ Icc (0:ℝ) 1, a i + (b i - a i) * t = x i := by
    have l := m.1 i
    have u := m.2 i
    rcases (h i).eq_or_lt with e|lt
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
    have p := sub_pos.mpr lt
    refine ⟨(x i-a i)/(b i-a i),⟨div_nonneg (sub_nonneg.mpr l) p.le,?_⟩,?_⟩
    · exact (div_le_one p).mpr (sub_le_sub_right u _)
    rw [mul_div_cancel₀ _ p.ne']
    ring
  choose y hy ey using h'
  exact ⟨y,⟨fun i => (hy i).1,fun i => (hy i).2⟩,funext ey⟩

theorem box_hull {a b : Z} (h : ∀ i, a i ≤ b i) :
    box a b = convexHull ℝ (range fun u => half (pick a b u)) := by
  have e : rect (half a) (half b) ∘ CubeExample.corner = fun u => half (pick a b u) := by
    ext u i
    change half a i + (half b i - half a i) * CubeExample.corner u i = _
    cases k : CubeExample.coords u i <;> simp [CubeExample.corner,CubeExample.val,k,pick,half]
  rw [box,← rect_image (mono h),CubeExample.cube_hull,AffineMap.image_convexHull,← range_comp,e]

end
end PolyHex.Prescribed.Unnumbered.Bend
