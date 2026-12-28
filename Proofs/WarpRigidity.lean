import BeltHeights
import WarpedNecessary
import FreeRows

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {L : ↥C → X → ℝ}

variable {h : X → ℝ}

/-- On a true-facet warped bicuboid every assignment which is affine on
    each panel is the restriction of one ambient affine function. -/
theorem warped_boundary_rigid (a : Admissible K B) (p : WarpedBicuboid B)
    (heights : PanelHeights B h) : ∃ f, Aff f ∧ ∀ x ∈ frontier K, h x = f x := by
  obtain ⟨v,⟨inj,r,list⟩,ind⟩ := p
  let D : Belt.Layout K B := ⟨a,v,r,inj,list⟩
  exact D.rigid ind heights

theorem warped_same_mesh (a : Admissible K B) (p : WarpedBicuboid B)
    (m : Mesh K B C) (r : Coherent K C h) :
    ∃ f, Aff f ∧ RegularLift K C (fun x => h x - f x) := by
  obtain ⟨f,u,e⟩ := warped_boundary_rigid a p (r.panels m)
  exact ⟨f,u,r.normalize u e⟩

theorem warped_free_iff (a : Admissible K B) (p : WarpedBicuboid B) (m : Mesh K B C) :
    (∃ h, RegularLift K C h) ↔ ∃ h, Coherent K C h := by
  refine ⟨fun ⟨h,r⟩ => ⟨h,r.coherent⟩,?_⟩
  rintro ⟨_,r⟩
  obtain ⟨_,_,t⟩ := warped_same_mesh a p m r
  exact ⟨_,t⟩

theorem warped_free_checks (a : Admissible K B) (p : WarpedBicuboid B) (m : Mesh K B C) :
    ∃ g : Across.Geometry B C, Nat.card (Across.FreeRow C) ≤ 96*C.card ∧
      ((∃ h, RegularLift K C h) ↔ ∃ c : Coefficients C, ∀ i, Across.FreeTest g c i) := by
  rw [warped_free_iff a p m]
  exact Across.free_sparse a.1 a.2.2.1 m

theorem warped_free_lower (a : Admissible K B) (p : WarpedBicuboid B)
    (m : Mesh K B C) (r : Coherent K C h) :
    10 ≤ C.card ∧ ∀ A ∈ C, ∃ x ∈ A.extremePoints ℝ, x ∈ interior K := by
  obtain ⟨_,_,t⟩ := warped_same_mesh a p m r
  obtain ⟨_,list,_⟩ := p
  have n := bicuboid_card (B:=B) ⟨_,list⟩
  have more : 6 < B.card := by omega
  exact ⟨n ▸ many_cells a m t more,fun _ j => new_corner a m t more j⟩

theorem warped_sample_free (m : Mesh Warp.solid Warp.skin C) :
    (∃ g : Across.Geometry Warp.skin C, Nat.card (Across.FreeRow C) ≤ 96*C.card ∧
      ((∃ h, RegularLift Warp.solid C h) ↔ ∃ c : Coefficients C, ∀ i, Across.FreeTest g c i)) ∧
    (∀ h, Coherent Warp.solid C h →
      10 ≤ C.card ∧ ∀ A ∈ C, ∃ x ∈ A.extremePoints ℝ, x ∈ interior Warp.solid) :=
  ⟨warped_free_checks warped_admissible Warp.warped m,
    fun _ r => warped_free_lower warped_admissible Warp.warped m r⟩

end PolyHex.Prescribed.Unnumbered.Lift
