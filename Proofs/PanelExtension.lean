import ChooseNormals
import CornerRegions

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
open PL.Neighborhood (above below)
variable {K : Set X} {B : Finset Tuple} {v : Tuple} {M : X →ₗ[ℝ] ℝ} {x : X}

/-- Extend the chosen orientation to every point where no other panel
is incident, by using a segment to the diagonal intersection. -/
theorem NormalAtPanel.extend (g : NormalAtPanel K v M) (cl : IsClosed K)
    (s : Surface K B) (b : v ∈ B) (h : x ∈ body v ∩ PanelTest.patch B v) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, M y < M x → y ∈ K := by
  obtain ⟨c,r,V,o,m,inward,_⟩ := g.center
  have a := PanelTest.center s b r
  let U := {y : X | segment ℝ c y ⊆ PanelTest.patch B v}
  have op : IsOpen U := Unbent.tube (f := fun _ => c) continuous_const continuous_id
    (PanelTest.op _ _)
  refine ⟨U,op,PanelTest.within s b a h,?_⟩
  intro y hy k
  have q : M y < M c := by rwa [g.flat _ a.1,← g.flat _ h.1]
  obtain ⟨z,t,l⟩ := FacetGeometry.near_point o m y
  have u : M z < M c := below M le_rfl q l
  have j : z ∈ segment ℝ c y := openSegment_subset_segment _ _ _ l
  have sub : segment ℝ z y ⊆ PanelTest.patch B v :=
    ((convex_segment _ _).segment_subset j (right_mem_segment _ _ _)).trans hy
  have low : segment ℝ z y ⊆ {p | M p < M c} :=
    (convex_halfSpace_lt M.isLinear _).segment_subset u q
  refine (Decode.constant cl (convex_segment (𝕜 := ℝ) z y).isPreconnected
    ?_ (left_mem_segment _ _ _) (right_mem_segment _ _ _)).mp (inward z t u)
  intro p hp f
  exact (low hp).ne ((g.flat p (PanelTest.single s (sub hp) f)).trans (g.flat _ a.1).symm)

theorem NormalAtPanel.necessary (g : NormalAtPanel K v M) (cl : IsClosed K)
    (s : Surface K B) (b : v ∈ B) (h : Cone.Visible K x) :
    M x < M (v 0) := by
  obtain ⟨c,r,V,o,m,_,out⟩ := g.center
  have a := PanelTest.center s b r
  have k := cl.frontier_subset ((s.skin c).mpr ⟨v,b,a.1⟩)
  obtain ⟨z,t,l⟩ := FacetGeometry.near_point o m x
  have i : z ∈ interior K := by
    obtain ⟨α,β,ha,hb,add,rfl⟩ := l
    have hi := h c k α ⟨ha.le,by linarith⟩
    rwa [show 1-α = β by linarith,add_comm] at hi
  have u : M z < M c := by
    by_contra! n
    obtain ⟨w,hit,ne⟩ := FacetGeometry.off_plane (o.inter isOpen_interior)
      (show (V ∩ interior K).Nonempty from ⟨z,t,i⟩) g.nz z
    rcases lt_or_gt_of_ne ne with u|u
    · have pos : 0 < M (-(w-z)) := by rw [map_neg]; exact neg_pos.mpr u
      obtain ⟨y,hy,seg⟩ := FacetGeometry.near_point (o.inter isOpen_interior) ⟨t,i⟩ (z + -(w-z))
      have r : M c < M (z + -(w-z)) := by
        rw [map_add]
        exact n.trans_lt (lt_add_of_pos_right _ pos)
      exact out y hy.1 (above M n r seg) (interior_subset hy.2)
    rw [map_sub] at u
    exact out w hit.1 (n.trans_lt (sub_pos.mp u)) (interior_subset hit.2)
  rw [← g.flat _ a.1]
  obtain ⟨α,β,_,pos,e,rfl⟩ := l
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at u
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith only [u,congrArg (fun t => t * M c) e]

end PolyHex.Prescribed.Unnumbered
