import BendMap
import BendBoundary

namespace PolyHex.Prescribed.Unnumbered.Bend
open Set Cubical BoundaryQuads
open CubeExample (cube)
noncomputable section

theorem pieces {ι : Type} [Finite ι] (a b : ι → Z) (S : Set X)
    (cv : ∀ f i, a f i ≤ b f i) (h : ∀ f, b f 0 ≤ 1 ∨ 1 ≤ a f 0)
    (full : ∀ x, x ∈ S ↔ ∃ f, x ∈ box (a f) (b f)) :
    PL.FiniteAffine S e ∧ PL.FiniteAffine (e '' S) e.symm := by
  let A := fun f => box (a f) (b f)
  let B := fun f => e '' A f
  constructor
  · refine ⟨range A,finite_range _,fun x => ?_,?_⟩
    · rw [full]
      exact ⟨fun ⟨f,u⟩ => ⟨_,mem_range_self f,u⟩,fun ⟨_,⟨f,q⟩,u⟩ => ⟨f,q.symm.subset u⟩⟩
    rintro _ ⟨f,rfl⟩
    obtain ⟨s,u,_⟩ := linear_piece (h f)
    exact ⟨⟨_,finite_range _,box_hull (cv f)⟩,front s,u⟩
  refine ⟨range B,finite_range _,fun x => ?_,?_⟩
  · constructor
    · rintro ⟨y,m,rfl⟩
      obtain ⟨f,z⟩ := (full y).mp m
      exact ⟨B f,mem_range_self f,mem_image_of_mem e z⟩
    rintro ⟨_,⟨f,rfl⟩,y,m,rfl⟩
    exact mem_image_of_mem e ((full y).mpr ⟨f,m⟩)
  rintro _ ⟨f,rfl⟩
  obtain ⟨s,u,v⟩ := linear_piece (h f)
  refine ⟨?_,rear s,v⟩
  change ∃ V : Set X, V.Finite ∧ e '' box (a f) (b f) = convexHull ℝ V
  rw [u.image_eq,box_hull (cv f),AffineMap.image_convexHull]
  exact ⟨_,(finite_range _).image _,rfl⟩

theorem piece_iso {S} (p : PL.FiniteAffine S e ∧ PL.FiniteAffine (e '' S) e.symm) :
    PL.PLIso S (e '' S) := by
  refine ⟨e,e.symm,e.continuous.continuousOn,e.symm.continuous.continuousOn,
    fun _ h => mem_image_of_mem e h,?_,⟨fun x _ => e.symm_apply_apply x,fun x _ => e.apply_symm_apply x⟩,p⟩
  rintro _ ⟨_,h,rfl⟩
  rwa [e.symm_apply_apply]

theorem ball : PL.Ball solid := piece_iso (pieces bottom top cube slab_order slab_ends cover)
theorem outer : PL.PLIso (frontier cube) (frontier solid) := by
  rw [solid,← e.image_frontier]
  exact piece_iso (pieces lo hi (frontier cube) ordered halves skin)

def v (u : RingVertex) := e (half (src u))
def quad (f : Fin 10) : Tuple := fun j => v (Warp.w f j)
def panels : Finset Tuple := by classical exact Finset.univ.image quad

theorem corners (f j) : raw f j ∈ tile f := by
  rw [tile_eq]
  exact subset_convexHull ℝ _ (mem_range_self j)

theorem actual (f) : body (quad f) = e '' tile f := by
  obtain ⟨s,a,_⟩ := linear_piece (halves f)
  have eq : quad f = front s ∘ raw f := funext (fun j => a (corners f j))
  change body (quad f) = e '' box (lo f) (hi f)
  rw [a.image_eq]
  change body (quad f) = front s '' tile f
  rw [tile_eq,body,body,AffineMap.image_convexHull,← range_comp,eq]

theorem listed_panel (t : Tuple) : t ∈ panels ↔ ∃ f, quad f = t := by
  classical
  simp [panels]

theorem rim (x : X) : x ∈ frontier solid ↔ ∃ t ∈ panels, x ∈ body t := by
  rw [solid,← e.image_frontier]
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨f,a⟩ := (skin u).mp h
    exact ⟨_,(listed_panel _).mpr ⟨f,rfl⟩,(actual f).symm.subset (mem_image_of_mem e a)⟩
  rintro ⟨t,m,h⟩
  obtain ⟨f,rfl⟩ := (listed_panel t).mp m
  rw [actual] at h
  obtain ⟨u,k,rfl⟩ := h
  exact mem_image_of_mem e ((skin u).mpr ⟨f,k⟩)

end
end PolyHex.Prescribed.Unnumbered.Bend
