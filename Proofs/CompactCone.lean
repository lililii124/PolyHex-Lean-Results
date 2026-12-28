import ConeContinuity

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads Star
open Cone (ray cone)
variable {K S T : Set X} {z w : X} {f F : X → X}

open Radial

theorem boundary_home (cp : IsCompact K) (ker : HasKernel K) :
    Nonempty (↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : X) 1)) := by
  obtain ⟨_,_,⟨z,h⟩,sub,vis⟩ := ker
  have hz := sub h
  have hv := vis z h
  have nz (x : ↥(frontier K)) : x.val - z ≠ 0 := by
    intro e
    exact x.property.2 ((sub_eq_zero.mp e).symm ▸ Cone.center_interior hz hv)
  let f : ↥(frontier K) → ↥(Metric.sphere (0 : X) 1) :=
    fun x => ⟨unit (x.val-z),unit_mem (nz x)⟩
  have cont : Continuous f :=
    (unit_cont (continuous_subtype_val.sub continuous_const) nz).subtype_mk _
  have atRay (x : ↥(frontier K)) :
      Cone.ray z (f x).val ‖x.val-z‖ = x.val := by
    change z + ‖x.val-z‖ • (‖x.val-z‖⁻¹ • (x.val-z)) = x.val
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (nz x)),add_sub_cancel]
  have one : Function.Injective f := by
    intro x y e
    have a := atRay x
    rw [e] at a
    have tx : Cone.ray z (f y).val ‖x.val-z‖ ∈ frontier K := a.symm ▸ x.property
    have ty : Cone.ray z (f y).val ‖y.val-z‖ ∈ frontier K := (atRay y).symm ▸ y.property
    have eq : ‖x.val-z‖ = ‖y.val-z‖ :=
      le_antisymm (Cone.frontier_last hv (norm_nonneg _) ty (cp.isClosed.frontier_subset tx))
        (Cone.frontier_last hv (norm_nonneg _) tx (cp.isClosed.frontier_subset ty))
    rw [eq,atRay] at a
    exact Subtype.ext a.symm
  have onto : Function.Surjective f := by
    intro u
    have ne : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm]; exact one_ne_zero)
    obtain ⟨t,ht,m⟩ := Cone.ray_hits cp.isClosed cp.isBounded hz hv ne
    refine ⟨⟨_,m⟩,Subtype.ext ?_⟩
    change unit (z + t • u.val - z) = u.val
    rw [add_sub_cancel_left,scale_unit u ht]
  letI : CompactSpace (↥(frontier K)) := isCompact_iff_compactSpace.mp (cp.of_isClosed_subset isClosed_frontier cp.isClosed.frontier_subset)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨one,onto⟩) cont⟩


theorem charts_cone (s : RadialSkin S z) (t : RadialSkin T w)
    (c : IsCompact S) (d : IsCompact T) (e : ↥S ≃ₜ ↥T)
    (m : Manifold (cone z S)) : Manifold (cone w T) := by
  obtain ⟨a,h,mf,A⟩ := as_map e
  obtain ⟨b,k,mg,B⟩ := as_map e.symm
  have l : LeftInvOn b a S := by
    intro x hx
    let u : ↥S := ⟨x,hx⟩
    exact (congrArg b (A u)).trans ((B _).trans (congrArg Subtype.val (e.symm_apply_apply u)))
  have r : LeftInvOn a b T := by
    intro x hx
    let u : ↥T := ⟨x,hx⟩
    exact (congrArg a (B u)).trans ((A _).trans (congrArg Subtype.val (e.apply_symm_apply u)))
  obtain ⟨F,f⟩ := s.extend a w
  obtain ⟨G,g⟩ := t.extend b z
  change Along S z w a F at f
  change Along T w z b G at g
  exact lift_charts m (radial_cont s c f h) (radial_cont t d g k)
    (f.into s mf) (g.into t mg)
    ⟨fun x _ => f.inverse g s mf l x,fun x _ => g.inverse f t mg r x⟩

theorem charts_kernel (cp : IsCompact K) (ker : HasKernel K) : Manifold K := by
  have c := CubeExample.domain
  have h := convex_kernel c CubeExample.cube_convex
  obtain ⟨z,s,p⟩ := Star.of_kernel c h
  obtain ⟨e⟩ := boundary_home c.compact h
  obtain ⟨f⟩ := boundary_home cp ker
  obtain ⟨_,_,⟨w,m⟩,sub,vis⟩ := ker
  have t : RadialSkin (frontier K) w :=
    ⟨fun n => n.2 (Cone.center_interior (sub m) (vis w m)),
      fun _ => Cone.unique_exit cp.isClosed cp.isBounded (sub m) (vis w m)⟩
  have d := charts_cone s t (frontier_compact c)
    (cp.of_isClosed_subset isClosed_frontier cp.isClosed.frontier_subset)
    (e.trans f.symm) (by rw [p]; exact c.manifold)
  rwa [Cone.cone_frontier cp.isClosed cp.isBounded (sub m) (vis w m)] at d

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
