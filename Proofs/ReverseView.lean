import OpenSide
import IdentifyRegion
import Mathlib.Analysis.Convex.Between

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads Star
open Cone (ray cone)
variable {K S T : Set X} {z w : X} {f F : X → X}

variable {n q : ℕ} {x : X}

theorem inward_ray (cl : IsClosed K) (Q : Grid K n q) (x : X) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y ∉ interior K → segment ℝ x y ⊆ (interior K)ᶜ := by
  obtain ⟨V,o,m,r⟩ := Q.quads_near x
  obtain ⟨a,pos,h⟩ := Metric.isOpen_iff.mp o x m
  have b : x ∈ Metric.ball x a := Metric.mem_ball_self pos
  refine ⟨_,Metric.isOpen_ball,b,?_⟩
  intro y g n z k iz
  have cut : ∃ u ∈ segment ℝ z y, u ∈ frontier K := by
    by_contra no
    have yk := (Decode.constant cl (convex_segment z y).isPreconnected
      (fun w d f => no ⟨w,d,f⟩) (left_mem_segment ℝ z y) (right_mem_segment ℝ z y)).mp
      (interior_subset iz)
    exact no ⟨y,right_mem_segment ℝ z y,subset_closure yk,n⟩
  obtain ⟨u,l,t⟩ := cut
  have uV := h ((convex_ball x a).segment_subset ((convex_ball x a).segment_subset b g k) g l)
  obtain ⟨i,bx,p⟩ := r u ⟨uV,t⟩
  have bet := (mem_segment_iff_wbtw.mp k).trans_right_left (mem_segment_iff_wbtw.mp l)
  exact ((Q.skin z).mpr ⟨i,(Q.quad i).convex.segment_subset bx p bet.mem_segment⟩).2 iz

theorem reflected_join {w y : X} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (mass : a+b = 1) :
    (segment ℝ x y ∩ segment ℝ (a • y + b • (x+(x-w))) w).Nonempty := by
  let t := (1+b)⁻¹
  have pt : 0 < t := inv_pos.mpr (by linarith)
  have ht : t * (1+b) = 1 := inv_mul_cancel₀ (by linarith)
  have sum : t + t*b = 1 := by linarith
  have eq : t*(2*b) + t*a = 1 := by
    linarith only [congrArg (fun k => t*k) mass,ht]
  refine ⟨_,⟨t*(2*b),t*a,mul_nonneg pt.le (by linarith),mul_nonneg pt.le ha,eq,rfl⟩,
    t,t*b,pt.le,(mul_pos pt hb).le,sum,?_⟩
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- For a polyhedral boundary an open set of interior viewpoints
reflects to one for the regular closed exterior. -/
theorem opposite (cl : IsClosed K) (Q : Grid K n q) (k : LocalKernel K x) :
    LocalKernel (interior K)ᶜ x := by
  obtain ⟨U,o,m,r⟩ := inward_ray cl Q x
  obtain ⟨V,W,v,i,j,h,s⟩ := k
  obtain ⟨d,t,sub⟩ := Metric.isOpen_iff.mp v x i
  let J := Metric.ball x d
  let f := fun u => x + (x-u)
  have c : Continuous f := continuous_const.add (continuous_const.sub continuous_id)
  have invol (u) : f (f u) = u := by simp [f]
  have b : x ∈ J := Metric.mem_ball_self t
  have p : x ∈ closure (J ∩ f ⁻¹' W) := by
    refine Metric.isOpen_ball.inter_closure ⟨b,?_⟩
    have inc : f '' W ⊆ f ⁻¹' W := by
      rintro _ ⟨u,a,rfl⟩
      exact (show f (f u) ∈ W from (invol u).symm ▸ a)
    have z : f x ∈ closure (f '' W) := by
      apply mem_closure_iff.mpr
      intro A a m
      obtain ⟨y,v,b⟩ := mem_closure_iff.mp h _ (a.preimage c) m
      exact ⟨f y,v,y,b,rfl⟩
    rw [show f x = x by simp [f]] at z
    exact closure_mono inc z
  refine ⟨U ∩ J,J ∩ f ⁻¹' W,o.inter Metric.isOpen_ball,⟨m,b⟩,
    Metric.isOpen_ball.inter (j.preimage c),p,?_⟩
  rintro y ⟨⟨hy,yj⟩,out⟩ u ⟨uj,uw⟩ z seg inside
  have zv := sub ((convex_ball x d).segment_subset yj uj seg)
  have leg := Unbent.interior_join (v.inter isOpen_interior) j
    (fun a n => s a ⟨n.1,interior_subset n.2⟩) (show z ∈ V ∩ interior K from ⟨zv,inside⟩)
    (show f u ∈ W from uw)
  obtain ⟨a,b,ha,hb,mass,eq⟩ := seg
  rcases hb.eq_or_lt with e|pos
  · rw [← e,add_zero] at mass
    rw [← e,mass,one_smul,zero_smul,add_zero] at eq
    exact out (eq.symm ▸ inside)
  obtain ⟨w,n,q⟩ := reflected_join (x := x) (y := y) (w := f u) ha pos mass
  change w ∈ segment ℝ (a • y + b • f (f u)) (f u) at q
  rw [invol,eq] at q
  exact r _ hy out n (leg q)

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
