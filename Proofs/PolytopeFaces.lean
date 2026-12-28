import LiftCertificate
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

namespace PolyHex.Prescribed.Unnumbered.Lift.View
open Set Cubical
variable {Q S T : Set Y}

theorem generated {V : Set Y} (c : Convex ℝ S) (e : IsExtreme ℝ (convexHull ℝ V) S) :
    S = convexHull ℝ (V ∩ S) := by
  let H := convexHull ℝ (V ∩ S)
  let D := {x | x ∈ convexHull ℝ V ∧ (x ∈ S → x ∈ H)}
  have init : V ⊆ D := fun _ h =>
    ⟨subset_convexHull ℝ V h,fun g => subset_convexHull ℝ _ ⟨h,g⟩⟩
  have cv : Convex ℝ D := by
    intro x hx y hy a b p q t
    refine ⟨convex_convexHull ℝ V hx.1 hy.1 p q t,?_⟩
    intro h
    rcases p.eq_or_lt with r|r
    · rw [← r,show b = 1 by linarith,zero_smul,one_smul,zero_add] at h ⊢
      exact hy.2 h
    rcases q.eq_or_lt with s|s
    · rw [← s,show a = 1 by linarith,zero_smul,one_smul,add_zero] at h ⊢
      exact hx.2 h
    obtain ⟨m,n⟩ := e.2 hx.1 hy.1 h ⟨a,b,r,s,t,rfl⟩
    exact convex_convexHull ℝ _ (hx.2 m) (hy.2 n) p q t
  have sub := convexHull_min init cv
  exact Subset.antisymm (fun _ h => (sub (e.1 h)).2 h)
    (convexHull_min inter_subset_right c)

theorem finite (q : Poly4 Q) : {S | Proper4 Q S}.Finite := by
  obtain ⟨V,v,eq⟩ := q.2.2.2
  refine (v.finite_subsets.image (convexHull ℝ)).subset ?_
  intro S s
  have e := s.2.2.2
  rw [eq] at e
  exact ⟨V ∩ S,inter_subset_left,(generated s.2.2.1 e).symm⟩

theorem compact (q : Poly4 Q) (s : Proper4 Q S) : IsCompact S := by
  obtain ⟨V,v,eq⟩ := q.2.2.2
  have e := s.2.2.2
  rw [eq] at e
  rw [generated s.2.2.1 e]
  exact (v.inter_of_left S).isCompact_convexHull

theorem larger (q : Poly4 Q) (s : Proper4 Q S) : ∃ T, Facet4 Q T ∧ S ⊆ T := by
  let A := {T | Proper4 Q T ∧ S ⊆ T}
  have fin : A.Finite := (finite q).subset (fun _ h => h.1)
  obtain ⟨T,h,m⟩ := fin.exists_maximal_wrt id A ⟨S,s,Subset.rfl⟩
  exact ⟨T,⟨h.1,fun U p e => m U ⟨p,h.2.trans e⟩ e⟩,h.2⟩

theorem near {x : Y} {U : Set Y} (o : IsOpen U) (h : x ∈ U) (y : Y) :
    ∃ z ∈ U, z ∈ openSegment ℝ x y := by
  have c : Continuous (fun t : ℝ => AffineMap.lineMap x y t) := by
    simp only [AffineMap.lineMap_apply_module']
    exact (continuous_id.smul continuous_const).add continuous_const
  have a : (0:ℝ) ∈ (fun t : ℝ => AffineMap.lineMap x y t) ⁻¹' U := by simpa using h
  obtain ⟨l,r,⟨p,q⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((o.preimage c).mem_nhds a)
  obtain ⟨t,pos,b⟩ := exists_between (lt_min q zero_lt_one)
  rw [openSegment_eq_image_lineMap]
  exact ⟨_,sub ⟨p.trans pos,b.trans_le (min_le_left _ _)⟩,
    t,⟨pos,b.trans_le (min_le_right _ _)⟩,rfl⟩

theorem boundary (s : Proper4 Q S) : S ⊆ frontier Q := by
  intro x h
  exact ⟨subset_closure (s.2.2.2.1 h),fun e => s.2.1 (extreme_full s.2.2.2 e h)⟩

end PolyHex.Prescribed.Unnumbered.Lift.View
