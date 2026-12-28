import HingeSystem
import HexFrontier
import HexCertificate

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {c : Coefficients C}

namespace Across

theorem exit_plane {A : Set X} {x y : X} (cl : IsClosed A)
    (hx : x ∈ interior A) (hy : y ∉ A) :
    ∃ w ∈ frontier A, w ∈ openSegment ℝ x y := by
  have cover : segment ℝ x y ⊆ A ∪ (interior A)ᶜ := by
    intro z _
    by_cases h : z ∈ A
    · exact Or.inl h
    exact Or.inr (fun t => h (interior_subset t))
  obtain ⟨w,seg,m,n⟩ := isPreconnected_closed_iff.mp
    (convex_segment x y).isPreconnected A (interior A)ᶜ cl isOpen_interior.isClosed_compl
    cover ⟨x,left_mem_segment ℝ x y,interior_subset hx⟩
      ⟨y,right_mem_segment ℝ x y,fun t => hy (interior_subset t)⟩
  refine ⟨w,⟨subset_closure m,n⟩,?_⟩
  obtain ⟨a,b,ha,hb,e,rfl⟩ := seg
  rcases ha.eq_or_lt with h|p
  · rw [← h,zero_add] at e
    rw [← h,zero_smul,e,one_smul,zero_add] at m
    exact (hy m).elim
  rcases hb.eq_or_lt with h|q
  · rw [← h,add_zero] at e
    rw [← h,zero_smul,e,one_smul,add_zero] at n
    exact (n hx).elim
  exact ⟨a,b,p,q,e,rfl⟩

theorem missing {p : Corner → X} (P : HexSupport.Planes p) {y : X}
    (out : y ∉ HexSupport.body p) :
    ∃ f, P.cut f y < P.rhs f := by
  obtain ⟨x,hx⟩ := P.full
  obtain ⟨w,hw,line⟩ := exit_plane P.certified.cell.closed hx out
  obtain ⟨f,hf⟩ := P.certified.frontier_cover hw
  have flat : P.cut f w = P.rhs f := ((P.side_eq f).subset hf).2
  have gt : P.rhs f < P.cut f x := by
    apply lt_of_le_of_ne (P.minimal f (interior_subset hx))
    intro eq
    exact (P.certified.face_frontier f
      ((P.side_eq f).symm.subset ⟨interior_subset hx,eq.symm⟩)).2 hx
  obtain ⟨a,b,ha,hb,e,rfl⟩ := line
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at flat
  have fixed : a * P.rhs f + b * P.rhs f = P.rhs f := by rw [← add_mul,e,one_mul]
  refine ⟨f,(mul_lt_mul_iff_of_pos_left hb).mp ?_⟩
  linarith only [fixed,flat,mul_lt_mul_of_pos_left gt ha]

theorem beyond (A : HexCell) {y : X} (out : y ∉ A.body) :
    ∃ S, Facet A.body S ∧ ∀ x ∈ S, ∀ w ∈ openSegment ℝ x y, w ∉ A.body := by
  obtain ⟨P⟩ := A.exists_planes
  rw [A.hull] at out ⊢
  obtain ⟨f,lt⟩ := missing P out
  refine ⟨_,P.side_facet f,?_⟩
  rintro x m _ ⟨a,b,_,hb,s,rfl⟩ mem
  have x0 : P.cut f x = P.rhs f := ((P.side_eq f).subset m).2
  have h := P.minimal f mem
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,x0] at h
  have fixed : a * P.rhs f + b * P.rhs f = P.rhs f := by rw [← add_mul,s,one_mul]
  linarith only [fixed,h,mul_lt_mul_of_pos_left lt hb]
end Across

end PolyHex.Prescribed.Unnumbered.Lift
