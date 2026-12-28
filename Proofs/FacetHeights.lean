import HubTriangles
import ScalePlanes

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads HexSupport CubeExample
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {A D U V : ↥C} {f g : X → ℝ}

set_option maxHeartbeats 4000000 in
theorem outside_edge : ∀ a b : Fin 6, axis a ≠ axis b →
    ∃ i j : Fin 4, i ≠ j ∧ ∀ k, ¬ On b (cycle a k) ↔ k = i ∨ k = j := by decide

theorem quad_three (q : Quad) (u : Aff f) (v : Aff g)
    (one : ∀ i j, f (q.v i) ≠ g (q.v i) → f (q.v j) ≠ g (q.v j) → i = j) :
    ∀ x ∈ q.body, f x = g x := by
  obtain ⟨z,a,b⟩ := q.diagonals
  apply u.agree_hull v (S := range q.v)
  rintro _ ⟨i,rfl⟩
  by_contra n
  have h (j) (d : i ≠ j) : f (q.v j) = g (q.v j) :=
    by_contra fun t => d (one i j n t)
  fin_cases i
  · exact n (u.across v b (show z ∈ openSegment ℝ (q.v 2) (q.v 0) by rw [openSegment_symm]; exact a)
      (h 1 (by decide)) (h 3 (by decide)) (h 2 (by decide)))
  · exact n (u.across v a (show z ∈ openSegment ℝ (q.v 3) (q.v 1) by rw [openSegment_symm]; exact b)
      (h 0 (by decide)) (h 2 (by decide)) (h 3 (by decide)))
  · exact n (u.across v b a (h 1 (by decide)) (h 3 (by decide)) (h 0 (by decide)))
  · exact n (u.across v a b (h 0 (by decide)) (h 2 (by decide)) (h 1 (by decide)))

/-- On an intercell face, agreement on the edge in a third cell
and at either remaining vertex implies agreement everywhere. -/
theorem edge_extend (s : Surface K B) (m : Mesh K B C)
    (d : Neighbors A D) (t : Neighbors A U) (ne : D ≠ U) (hit : Triple A D U) :
    ∃ y ∈ A.val ∩ D.val, y ∉ U.val ∧ ∀ f g : X → ℝ, Aff f → Aff g →
      (∀ x ∈ A.val ∩ D.val, x ∈ U.val → f x = g x) → f y = g y →
      ∀ x ∈ A.val ∩ D.val, f x = g x := by
  obtain ⟨p,⟨P⟩,face⟩ := facets m A
  obtain ⟨i,a⟩ := face D d
  obtain ⟨j,b⟩ := face U t
  have ij : i ≠ j := by rintro rfl; exact ne (different s m d t (a.symm.trans b))
  obtain ⟨k,l,_,outside⟩ := outside_edge _ _ ((hit_axis P a b ij).mp hit)
  have mem (r) := a.subset (side_mem p i r)
  have iff' (r) : p (cycle i r) ∉ U.val ↔ r = k ∨ r = l := by
    rw [← outside,← P.side_iff,b,mem_inter_iff,and_iff_right (mem r).1]
  refine ⟨_,mem k,(iff' k).mpr (Or.inl rfl),?_⟩
  intro f g u v common atK x hx
  refine quad_three (P.quad i) u v ?_ x (a.symm.subset hx)
  have atL (r) (h : f (p (cycle i r)) ≠ g (p (cycle i r))) : r = l := by
    have miss : p (cycle i r) ∉ U.val := fun y => h (common _ (mem r) y)
    exact ((iff' r).mp miss).resolve_left (by rintro rfl; exact h atK)
  exact fun r w h q => (atL _ h).trans (atL _ q).symm

end PolyHex.Prescribed.Unnumbered.Lift.Across
