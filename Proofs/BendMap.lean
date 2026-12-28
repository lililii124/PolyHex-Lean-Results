import BendIndex

namespace PolyHex.Prescribed.Unnumbered.Bend
open Set Cubical BoundaryQuads
open CubeExample (cube)
noncomputable section

def fold (x : X) : X := ![2*x 0,2*x 1,2*x 2 + |2*x 0-1|]
def unbend (x : X) : X := ![x 0/2,x 1/2,(x 2 - |x 0-1|)/2]

def e : X ≃ₜ X where
  toFun := fold
  invFun := unbend
  left_inv := fun x => by ext i; fin_cases i <;> simp [unbend,fold]
  right_inv := fun x => by ext i; fin_cases i <;> simp [unbend,fold] <;> ring
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [fold] <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [unbend] <;> fun_prop

def front (s : ℝ) : X →ᵃ[ℝ] X where
  toFun x := ![2*x 0,2*x 1,2*x 2 + s*(2*x 0-1)]
  linear :=
    { toFun := fun x => ![2*x 0,2*x 1,2*x 2 + 2*s*x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  map_vadd' := by
    intro x y
    change (![2*(y+x) 0,2*(y+x) 1,2*(y+x) 2 + s*(2*(y+x) 0-1)] : X) =
      ![2*y 0,2*y 1,2*y 2+2*s*y 0] + ![2*x 0,2*x 1,2*x 2+s*(2*x 0-1)]
    ext i
    fin_cases i <;> simp <;> ring

def rear (s : ℝ) : X →ᵃ[ℝ] X where
  toFun x := ![x 0/2,x 1/2,(x 2 - s*(x 0-1))/2]
  linear :=
    { toFun := fun x => ![x 0/2,x 1/2,(x 2-s*x 0)/2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  map_vadd' := by
    intro x y
    change (![(y+x) 0/2,(y+x) 1/2,((y+x) 2 - s*((y+x) 0-1))/2] : X) =
      ![y 0/2,y 1/2,(y 2-s*y 0)/2] + ![x 0/2,x 1/2,(x 2-s*(x 0-1))/2]
    ext i
    fin_cases i <;> simp <;> ring

theorem front_back (s) (x) : rear s (front s x) = x := by
  ext i
  fin_cases i <;> simp [front,rear]

theorem linear_piece {a b : Z} (h : b 0 ≤ 1 ∨ 1 ≤ a 0) :
    ∃ s, EqOn e (front s) (box a b) ∧ EqOn e.symm (rear s) (e '' box a b) := by
  have f : ∃ s, EqOn e (front s) (box a b) := by
    rcases h with l|r
    · refine ⟨-1,fun x m => ?_⟩
      have u : (b 0 : ℝ) ≤ 1 := by exact_mod_cast l
      have v : x 0 ≤ (b 0 : ℝ)/2 := m.2 0
      change fold x = ![2*x 0,2*x 1,2*x 2 + (-1)*(2*x 0-1)]
      simp only [fold,abs_of_nonpos (show 2*x 0-1 ≤ 0 by linarith),neg_one_mul]
    refine ⟨1,fun x m => ?_⟩
    have u : (1:ℝ) ≤ a 0 := by exact_mod_cast r
    have v : (a 0 : ℝ)/2 ≤ x 0 := m.1 0
    change fold x = ![2*x 0,2*x 1,2*x 2 + 1*(2*x 0-1)]
    simp only [fold,abs_of_nonneg (show 0 ≤ 2*x 0-1 by linarith),one_mul]
  obtain ⟨s,u⟩ := f
  refine ⟨s,u,?_⟩
  rintro _ ⟨x,m,rfl⟩
  rw [e.symm_apply_apply,u m,front_back]

def solid := e '' cube
theorem domain : Domain solid := PL.image_domain CubeExample.domain e

theorem mem (x : X) : x ∈ solid ↔
    (0 ≤ x 0 ∧ x 0 ≤ 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 2) ∧
    |x 0-1| ≤ x 2 ∧ x 2 ≤ 2+|x 0-1| := by
  have iff : x ∈ solid ↔ e.symm x ∈ cube := by
    have f := e.injective.mem_set_image (s:=cube) (a:=e.symm x)
    rw [e.apply_symm_apply] at f
    exact f
  rw [iff]
  change ((∀ i, (0:X) i ≤ unbend x i) ∧ (∀ i, unbend x i ≤ (1:X) i)) ↔ _
  norm_num [Fin.forall_fin_succ,unbend]
  constructor <;> intro h <;> (repeat' apply And.intro) <;> linarith

end
end PolyHex.Prescribed.Unnumbered.Bend
