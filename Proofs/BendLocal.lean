import BendExample
import FlatTransport

namespace PolyHex.Prescribed.Unnumbered.Bend
open Set Cubical BoundaryQuads
open CubeExample (cube)
noncomputable section

open Unbent

theorem nonconvex : ¬ Convex ℝ solid := by
  intro h
  have l : (![0,0,3] : X) ∈ solid := by norm_num [mem]
  have r : (![2,0,3] : X) ∈ solid := by norm_num [mem]
  have m := (mem _).mp (h l r (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num))
  norm_num at m

theorem between {x y d c : ℝ} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b=1)
    (l : d ≤ x ∧ x ≤ c) (r : d ≤ y ∧ y ≤ c) : d ≤ a*x+b*y ∧ a*x+b*y ≤ c := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l.1 ha,mul_le_mul_of_nonneg_left r.1 hb,
      congrArg (fun t : ℝ => t*d) ab]
  linarith only [mul_le_mul_of_nonneg_left l.2 ha,mul_le_mul_of_nonneg_left r.2 hb,
    congrArg (fun t : ℝ => t*c) ab]

theorem piece {S : Set X} (cv : Convex ℝ S)
    (sel : (∀ x ∈ S, x 0 ≤ 1) ∨ (∀ x ∈ S, 1 ≤ x 0) ∨ (∀ x ∈ S, x 2 ≤ 2)) :
    Convex ℝ (solid ∩ S) := by
  intro x u y v a b ha hb ab
  have m := cv u.2 v.2 ha hb ab
  have l := (mem _).mp u.1
  have r := (mem _).mp v.1
  refine ⟨(mem _).mpr ⟨between a b ha hb ab l.1 r.1,between a b ha hb ab l.2.1 r.2.1,?_,?_⟩,m⟩
  · obtain ⟨l₁,l₂⟩ := abs_le.mp l.2.2.1
    obtain ⟨r₁,r₂⟩ := abs_le.mp r.2.2.1
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left l₁ ha,mul_le_mul_of_nonneg_left r₁ hb,ab]
    linarith only [mul_le_mul_of_nonneg_left l₂ ha,mul_le_mul_of_nonneg_left r₂ hb,ab]
  have p := l.2.2.2
  have q := r.2.2.2
  rcases sel with s|s|s
  · rw [abs_of_nonpos (sub_nonpos.mpr (s x u.2))] at p
    rw [abs_of_nonpos (sub_nonpos.mpr (s y v.2))] at q
    rw [abs_of_nonpos (sub_nonpos.mpr (s _ m))]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left p ha,mul_le_mul_of_nonneg_left q hb,ab]
  · rw [abs_of_nonneg (sub_nonneg.mpr (s x u.2))] at p
    rw [abs_of_nonneg (sub_nonneg.mpr (s y v.2))] at q
    rw [abs_of_nonneg (sub_nonneg.mpr (s _ m))]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left p ha,mul_le_mul_of_nonneg_left q hb,ab]
  exact (s _ m).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem near {x : X} (d : x 0 ≠ 1 ∨ x 2 < 2) : Local solid x := by
  rcases d with d|d
  · rcases lt_or_gt_of_ne d with h|h
    · obtain ⟨r,p,t⟩ := Metric.isOpen_iff.mp
        (isOpen_lt (continuous_apply (0:Fin 3) : Continuous (fun x : X => x 0)) continuous_const) x h
      exact ⟨r,p,piece (convex_ball _ _) (.inl fun _ m => le_of_lt (t m))⟩
    obtain ⟨r,p,t⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const (continuous_apply (0:Fin 3) : Continuous (fun x : X => x 0))) x h
    exact ⟨r,p,piece (convex_ball _ _) (.inr (.inl fun _ m => le_of_lt (t m)))⟩
  obtain ⟨r,p,t⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_apply (2:Fin 3) : Continuous (fun x : X => x 2)) continuous_const) x d
  exact ⟨r,p,piece (convex_ball _ _) (.inr (.inr fun _ m => le_of_lt (t m)))⟩

end
end PolyHex.Prescribed.Unnumbered.Bend
