import BoundaryStart
import OrthogonalSlide

namespace PolyHex.Prescribed.Unnumbered.Sweep
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v x y z : X} {j : Fin F × Bool}

open Aperture TrianglePlanes

theorem height {V : Set X} (small : V.Finite) :
    ∃ H : X →ₗ[ℝ] ℝ, InjOn H V := by
  classical
  letI := small.fintype
  let I := {p : ↥V × ↥V // p.1.val ≠ p.2.val}
  let g : I → X →ₗ[ℝ] ℝ := fun p => normal p.val.1.val p.val.2.val
  have nz (i : I) : g i ≠ 0 := by
    intro h
    exact Unbent.nonzero i.property (congrArg (fun f : X →ₗ[ℝ] ℝ =>
      f (i.val.2.val-i.val.1.val)) h)
  obtain ⟨u,m⟩ := (PlaneCut.generic_dense g (fun _ => 0) nz).nonempty
  refine ⟨normal 0 u,fun x hx y hy e => ?_⟩
  by_contra n
  let i : I := ⟨(⟨x,hx⟩,⟨y,hy⟩),n⟩
  have eq : normal x y u = normal 0 u (y-x) := by
    simp only [normal,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,Pi.sub_apply,sub_zero]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  apply m i
  change normal x y u = 0
  rw [eq,map_sub,e,sub_self]

structure Chart (S V : Set X) where
  H : X →ₗ[ℝ] ℝ
  N : X →ₗ[ℝ] ℝ
  distinct : InjOn H V
  separate : ∀ x ∈ S, ∀ y ∈ S, H x = H y → N x = N y → x = y
  convex : Convex ℝ S

theorem coordinates {w : Fin 3 → X} (h : AffineIndependent ℝ w) {V : Set X}
    (small : V.Finite) : Nonempty (Chart (Tri w) V) := by
  obtain ⟨u,_,hi⟩ := fourth w h
  let W := (Fin.cons u w : Fin 4 → X)
  obtain ⟨H,inj⟩ := height (small.union (finite_range w))
  have ne : H (W 1) ≠ H (W 2) := by
    intro e
    have z : w 0 = w 1 := inj (Or.inr (mem_range_self 0)) (Or.inr (mem_range_self 1)) e
    exact (by decide : (0 : Fin 3) ≠ 1) (h.injective z)
  have eval (p) : ∑ i, bary hi p i • W i = p := evaluation hi p
  have hz {p} (k : p ∈ Tri w) : bary hi p 0 = 0 :=
    (equation hi p 0).symm.trans (sub_eq_zero.mpr ((base_test hi p).mp k).2)
  refine ⟨⟨H,L hi 3,inj.mono subset_union_left,?_,convex_convexHull ℝ _⟩⟩
  intro a ma b mb e g
  have last : bary hi a 3 = bary hi b 3 := by rw [← equation,← equation,g]
  have q := (mass hi a).trans (mass hi b).symm
  have r := (congrArg H (eval a)).trans (e.trans (congrArg H (eval b)).symm)
  simp only [Fin.sum_univ_four,hz ma,hz mb,last,map_add,map_smul,smul_eq_mul] at q r
  have second : bary hi a 1 = bary hi b 1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (bary hi a 1 - bary hi b 1) * (H (W 1)-H (W 2)) = 0 by
      linarith only [r,congrArg (fun t : ℝ => t * H (W 2)) q])).resolve_right (sub_ne_zero.mpr ne)
  have third : bary hi a 2 = bary hi b 2 := by linarith only [q,second]
  have eq : bary hi a = bary hi b := by
    ext i
    fin_cases i
    · exact (hz ma).trans (hz mb).symm
    · exact second
    · exact third
    · exact last
  exact (eval a).symm.trans (by rw [eq,eval])

end PolyHex.Prescribed.Unnumbered.Sweep
