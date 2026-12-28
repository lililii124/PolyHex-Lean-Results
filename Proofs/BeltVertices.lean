import BeltIndices

namespace PolyHex.Prescribed.Unnumbered.Lift.Belt
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace Layout
variable (D : Layout K B)

def face (p : Panel) : Tuple := panelTuple D.v D.r p
def block (i : Fin 2) : Corner → X := D.v ∘ node i
def region (i : Fin 2) := HexSupport.body (D.block i)
def waist := convexHull ℝ (range (D.v ∘ mid))

include D in
theorem shape : Bicuboid B := ⟨D.v,D.inj,D.r,D.faces⟩

theorem listed (p) : D.face p ∈ B := (D.faces _).mpr ⟨p,rfl⟩

theorem quad (p) : ∃ g : Quad, g.v = D.face p :=
  (D.input.2.1.strict _ (D.listed p)).exists_quad

theorem fac (p) : Facet K (body (D.face p)) :=
  (D.input.2.2.2.2 _).mpr ⟨_,D.listed p,rfl⟩

theorem locate (p) (j) : ∃ k, D.face p k = D.v (panelVertex p j) := by
  obtain ⟨k,e⟩ := reading_onto (D.r p) j
  exact ⟨k,by rw [← e]; rfl⟩

theorem vertex (x : RingVertex) : D.v x ∈ K.extremePoints ℝ := by
  obtain ⟨p,j,rfl⟩ := incident x
  obtain ⟨k,h⟩ := D.locate p j
  apply (D.fac p).1.2.2.2.extremePoints_subset_extremePoints
  obtain ⟨g,u⟩ := D.quad p
  rw [← h,← u]
  exact g.corners k

theorem member (p) (x) : D.v x ∈ body (D.face p) ↔ ∃ j, panelVertex p j = x := by
  constructor
  · intro h
    have t := inter_extremePoints_subset_extremePoints_of_subset
      (D.fac p).1.2.2.2.1 ⟨h,D.vertex x⟩
    obtain ⟨k,e⟩ := extremePoints_convexHull_subset t
    exact ⟨readAt (D.r p) k,D.inj e⟩
  · rintro ⟨j,rfl⟩
    exact subset_convexHull ℝ _ (D.locate p j)

theorem sides (i f) (ne : f ≠ 5) :
    HexSupport.sideBody (D.block i) f = body (D.face (address i f)) := by
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨j,e⟩ := (slot i f ne _).mpr ((HexSupport.on_cycle f _).mpr ⟨k,rfl⟩)
    obtain ⟨w,u⟩ := D.locate (address i f) j
    exact ⟨w,u.trans (congrArg D.v e)⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨k,e⟩ := face_range i f ne (readAt (D.r (address i f)) j)
    exact ⟨k,congrArg D.v e⟩

theorem bottom (i) : HexSupport.sideBody (D.block i) 5 = D.waist := by
  have e : D.block i ∘ CubeExample.cycle 5 = D.v ∘ mid := by
    funext j
    fin_cases j <;> rfl
  exact congrArg (fun f => convexHull ℝ (range f)) e

theorem diagonal_inside : ∃ z ∈ interior K, z ∈ openSegment ℝ (D.v (mid 0)) (D.v (mid 2)) := by
  let x := D.v (mid 0)
  let y := D.v (mid 2)
  have seg : (1/2:ℝ) • x + (1/2:ℝ) • y ∈ openSegment ℝ x y :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have a := (D.vertex (mid 0)).1
  have b := (D.vertex (mid 2)).1
  have mem := D.input.2.2.1.openSegment_subset a b seg
  refine ⟨_,?_,seg⟩
  by_contra no
  obtain ⟨w,k,h⟩ := (D.input.2.1.skin _).mp ⟨subset_closure mem,no⟩
  obtain ⟨p,rfl⟩ := (D.faces w).mp k
  have both := (D.fac p).1.2.2.2.2 a b h seg
  obtain ⟨i,u⟩ := (D.member p _).mp both.1
  obtain ⟨j,v⟩ := (D.member p _).mp both.2
  exact opposite p i j u v

theorem hidden : ¬ D.waist ⊆ frontier K := by
  obtain ⟨x,h,u⟩ := D.diagonal_inside
  have inc (j) : D.v (mid j) ∈ D.waist := subset_convexHull _ _ (mem_range_self j)
  exact fun sub => (sub ((convex_convexHull ℝ _).openSegment_subset (inc 0) (inc 2) u)).2 h

end Layout

end PolyHex.Prescribed.Unnumbered.Lift.Belt
