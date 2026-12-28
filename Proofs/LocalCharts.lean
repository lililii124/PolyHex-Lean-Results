import CompactCone
import Visibility

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads Star
open Cone (ray cone)
variable {K S T : Set X} {z w : X} {f F : X → X}

def Chart (K : Set X) (x : X) : Prop :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
    Nonempty (↥(U ∩ K) ≃ₜ ↥(V ∩ HalfSpace))

def nested (A W : Set X) : ↥(W ∩ A) ≃ₜ {y : A // y.val ∈ W} where
  toFun := fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩
  invFun := fun y => ⟨y.val.val,y.property,y.val.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem within {x : X} (d : Manifold S) (m : x ∈ K)
    {W : Set X} (o : IsOpen W) (a : x ∈ W) (eq : W ∩ K = W ∩ S) : Chart K x := by
  obtain ⟨U,V,u,v,b,⟨e⟩⟩ := d x (eq.subset ⟨a,m⟩).2
  have p : IsOpen {y : ↥(V ∩ HalfSpace) | (e.symm y).val ∈ W} :=
    o.preimage (continuous_subtype_val.comp e.symm.continuous)
  obtain ⟨R,r,h⟩ := isOpen_induced_iff.mp p
  have iff (y : ↥(U ∩ S)) : y.val ∈ W ↔ (e y).val ∈ R := by
    change _ ↔ e y ∈ Subtype.val ⁻¹' R
    rw [h]
    simp
  have q : (W ∩ U) ∩ K = W ∩ (U ∩ S) := by
    rw [inter_comm W U,inter_assoc,eq,← inter_assoc,inter_comm U W,inter_assoc]
  refine ⟨_,_,o.inter u,r.inter v,⟨a,b⟩,?_⟩
  rw [q,inter_assoc]
  exact ⟨((nested _ W).trans (e.subtype iff)).trans (nested _ R).symm⟩

theorem local_chart (cp : IsCompact K) {x : X} (h : x ∈ K) (k : LocalKernel K x) :
    Chart K x := by
  obtain ⟨U,W,o,m,u,n,vis⟩ := k
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds m)
  let A := K ∩ Metric.closedBall x r
  let V := Metric.ball x r ∩ W
  have a : x ∈ Metric.ball x r := Metric.mem_ball_self pos
  have b : IsOpen V := Metric.isOpen_ball.inter u
  have incl : V ⊆ A := by
    intro y t
    exact ⟨vis x ⟨m,h⟩ _ t.2 (right_mem_segment ℝ _ _),Metric.ball_subset_closedBall t.1⟩
  have ker : HasKernel A := by
    refine ⟨V,b,mem_closure_iff.mp n _ Metric.isOpen_ball a,incl,?_⟩
    intro y t
    apply Visibility.visible_of_open b t
    intro z e w c i l
    have seg : Visibility.point w z i ∈ segment ℝ w z :=
      ⟨_,_,sub_nonneg.mpr l.2,l.1,sub_add_cancel _ _,rfl⟩
    exact ⟨vis w ⟨sub c.2,c.1⟩ _ e.2 seg,
      (convex_closedBall x r).segment_subset c.2 (incl e).2 seg⟩
  have comp : IsCompact A := cp.inter_right Metric.isClosed_ball
  refine within (charts_kernel comp ker) h Metric.isOpen_ball a ?_
  exact Subset.antisymm (fun _ p => ⟨p.1,p.2,Metric.ball_subset_closedBall p.1⟩)
    (fun _ p => ⟨p.1,p.2.1⟩)

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
