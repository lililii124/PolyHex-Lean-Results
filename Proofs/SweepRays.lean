import SweepHeight

namespace PolyHex.Prescribed.Unnumbered.Sweep
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v x y z : X} {j : Fin F × Bool}

variable {S V : Set X}

theorem between (H : X →ₗ[ℝ] ℝ) (r : ℝ) (a : H x < r) (b : r < H y) :
    ∃ z ∈ openSegment ℝ x y, H z = r := by
  have p := sub_pos.mpr (a.trans b)
  let s := (H y - r)/(H y-H x)
  let t := (r-H x)/(H y-H x)
  have one : s+t=1 := by
    unfold s t
    rw [← add_div,div_eq_iff p.ne']
    ring
  refine ⟨s • x + t • y,⟨s,t,div_pos (sub_pos.mpr b) p,div_pos (sub_pos.mpr a) p,one,rfl⟩,?_⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold s t
  field_simp
  ring

theorem level (H : X →ₗ[ℝ] ℝ) (p : z ∈ openSegment ℝ x y)
    (e : H y = H x) : H z = H x := by
  obtain ⟨a,b,_,_,s,rfl⟩ := p
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,e,← add_mul,s,one_mul]

namespace Chart
variable (D : Chart S V)

def Ray (x : X) (b : Bool) (r : X) :=
  r ∈ S ∧ D.H r = D.H x ∧
  (if b then D.N x < D.N r else D.N r < D.N x)

def Hits (x : X) (b : Bool) (A : Set X) :=
  x ∈ A ∧ ∃ r ∈ A, D.Ray x b r

theorem same_side {r s : X} {b : Bool} (h : x ∈ S)
    (p : D.Ray x b r) (q : D.Ray x b s) :
    ∃ z, z ∈ openSegment ℝ x r ∧ z ∈ openSegment ℝ x s := by
  suffices a : ∃ y ∈ openSegment ℝ x r, ∃ w ∈ openSegment ℝ x s, D.N y = D.N w by
    obtain ⟨y,i,w,j,k⟩ := a
    have eq := D.separate y (D.convex.segment_subset h p.1 (openSegment_subset_segment ℝ _ _ i))
      w (D.convex.segment_subset h q.1 (openSegment_subset_segment ℝ _ _ j))
      ((level D.H i p.2.1).trans (level D.H j q.2.1).symm) k
    exact ⟨y,i,eq.symm ▸ j⟩
  have u := p.2.2
  have v := q.2.2
  cases b
  · change D.N r < D.N x at u
    change D.N s < D.N x at v
    obtain ⟨c,a,k⟩ := exists_between (max_lt u v)
    obtain ⟨y,f,e⟩ := between D.N c ((le_max_left _ _).trans_lt a) k
    obtain ⟨w,g,t⟩ := between D.N c ((le_max_right _ _).trans_lt a) k
    exact ⟨y,by rw [openSegment_symm]; exact f,w,by rw [openSegment_symm]; exact g,e.trans t.symm⟩
  change D.N x < D.N r at u
  change D.N x < D.N s at v
  obtain ⟨c,k,a⟩ := exists_between (lt_min u v)
  obtain ⟨y,f,e⟩ := between D.N c k (a.trans_le (min_le_left _ _))
  obtain ⟨w,g,t⟩ := between D.N c k (a.trans_le (min_le_right _ _))
  exact ⟨y,f,w,g,e.trans t.symm⟩

theorem transfer {i k : Fin T} {b : Bool} {r : X}
    (h : x ∈ S) (p : x ∈ Tet (t.vertices i)) (m : r ∈ Tet (t.vertices i))
    (tag : D.Ray x b r) (hit : D.Hits x b (Tet (t.vertices k))) :
    r ∈ Tet (t.vertices k) := by
  obtain ⟨s,z,q⟩ := hit.2
  obtain ⟨u,a,c⟩ := D.same_side h tag q
  have ix : u ∈ Tet (t.vertices i) := (convex_convexHull ℝ _).segment_subset p m
    (openSegment_subset_segment ℝ _ _ a)
  have kx : u ∈ Tet (t.vertices k) := (convex_convexHull ℝ _).segment_subset hit.1 z
    (openSegment_subset_segment ℝ _ _ c)
  exact ((t.contact i k).2 p m ⟨ix,kx⟩ a).2.2

end Chart

end PolyHex.Prescribed.Unnumbered.Sweep
