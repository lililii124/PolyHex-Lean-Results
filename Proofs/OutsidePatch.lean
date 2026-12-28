import BallDomain

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

namespace LocalImage
variable {S T A W U : Set X} {f g : X → X} {x y a : X}

theorem same_side (cl : IsClosed T) (control : ∀ p ∈ W, p ∈ frontier T → p ∈ A)
    (path : segment ℝ x y ⊆ W) (free : ∀ p ∈ segment ℝ x y, p ∉ A) :
    x ∈ T ↔ y ∈ T := by
  have h (u v : X) (line : segment ℝ u v ⊆ segment ℝ x y) (a : u ∈ T) : v ∈ T := by
    by_contra n
    have cover : segment ℝ u v ⊆ T ∪ (interior T)ᶜ := by
      intro z _
      by_cases m : z ∈ T
      · exact Or.inl m
      exact Or.inr fun j => m (interior_subset j)
    obtain ⟨p,hp,pt,no⟩ := isPreconnected_closed_iff.mp
      (convex_segment u v).isPreconnected T (interior T)ᶜ cl isOpen_interior.isClosed_compl
      cover ⟨u,left_mem_segment ℝ u v,a⟩
        ⟨v,right_mem_segment ℝ u v,fun i => n (interior_subset i)⟩
    exact free p (line hp) (control p (path (line hp)) ⟨subset_closure pt,no⟩)
  exact ⟨h x y Subset.rfl,h y x (by rw [segment_symm])⟩

theorem outward (cv : Convex ℝ A) (base : a ∈ A) (outside : x ∉ A)
    {t : ℝ} (pos : 0 < t) : ∀ p ∈ segment ℝ x (x + t • (x-a)), p ∉ A := by
  rw [segment_eq_image']
  rintro _ ⟨r,hr,rfl⟩
  change x + r • (x + t • (x-a) - x) ∉ A
  rw [add_sub_cancel_left,smul_smul]
  rcases hr.1.eq_or_lt with e|u
  · rwa [← e,zero_mul,zero_smul,add_zero]
  intro h
  exact outside (cv.openSegment_subset base h (PlaneCut.extend_segment x a (mul_pos u pos)))

/-- Near a frontier point, the outside of a full closed convex patch is
locally connected. Extend two short segments away from the same interior
point until their ends belong to one open ball disjoint from the patch. -/
theorem squeeze (cl : IsClosed T) (o : IsOpen W) (m : y ∈ W) (bd : y ∈ frontier T)
    (ca : IsClosed A) (cv : Convex ℝ A) (full : (interior A).Nonempty)
    (sub : A ⊆ T) (control : ∀ p ∈ W, p ∈ frontier T → p ∈ A) :
    ∃ V : Set X, IsOpen V ∧ y ∈ V ∧ V ∩ T ⊆ A := by
  obtain ⟨a,ha⟩ := full
  obtain ⟨r,hr,small⟩ := Metric.isOpen_iff.mp o y m
  let B := Metric.ball y r
  obtain ⟨t,pos,step⟩ := PlaneCut.small_step Metric.isOpen_ball (Metric.mem_ball_self hr) (y-a)
  let F : X → X := fun p => p + t • (p-a)
  have miss : F y ∉ A := by
    intro h
    exact bd.2 (interior_mono sub (cv.openSegment_interior_self_subset_interior ha h
      (PlaneCut.extend_segment y a pos)))
  obtain ⟨u,hu,k⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter ca.isOpen_compl)
    (F y) (show F y ∈ B ∩ Aᶜ from ⟨step,miss⟩)
  let D := Metric.ball (F y) u
  let V := B ∩ F ⁻¹' D
  have cf : Continuous F := continuous_id.add
    (continuous_const.smul (continuous_id.sub continuous_const))
  have vo : IsOpen V := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage cf)
  have atY : y ∈ V := ⟨Metric.mem_ball_self hr,Metric.mem_ball_self hu⟩
  have no : ¬ V ⊆ T := fun h => bd.2 (interior_maximal h vo atY)
  obtain ⟨w,bad,wt⟩ := Set.not_subset.mp no
  have move (x : X) (h : x ∈ V) (out : x ∉ A) : x ∈ T ↔ F x ∈ T :=
    same_side cl control (((convex_ball y r).segment_subset h.1 (k h.2).1).trans small)
      (outward cv (interior_subset ha) out pos)
  refine ⟨V,vo,atY,?_⟩
  rintro x ⟨h,xt⟩
  by_contra n
  have join := (convex_ball (F y) u).segment_subset (show F x ∈ D from h.2) (show F w ∈ D from bad.2)
  have ends : F x ∈ T ↔ F w ∈ T :=
    same_side cl control (fun _ i => small (k (join i)).1) (fun _ i => (k (join i)).2)
  exact wt ((move w bad (fun h => wt (sub h))).mpr (ends.mp ((move x h n).mp xt)))

end LocalImage

end PolyHex.Prescribed.Unnumbered.PL
