import InitialWeights
import ProjectedCenters
import ProjectInterior

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical SJ Frame
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}
variable {η : ℝ} {T : Set FourNodes} {W : Set ℝ} {z : Zoom}

def Pyramids (A : ChartFamily Turns.roof) (T : Set FourNodes) (W : Set ℝ) :=
  ∀ (z : Zoom) (e : Chart) (x : Fin 5 → X) (w : Fin 5 → ℝ),
    Realizes e.toLinearMap referencePyramid x w → z.apply ∘ framePart x ∈ T →
    (∀ j, w j ∈ W) → A.Contains z e.toLinearMap

theorem pyramid_family (t : Tets T) (s : Scalars W) :
    ∃ A : ChartFamily Turns.roof, Pyramids A T W := by
  let sel : Fin 4 → Fin 5 := ![0,1,2,4]
  have eq (x : Fin 5 → X) : x ∘ sel = framePart x := by
    funext i; fin_cases i <;> rfl
  have hi : AffineIndependent ℝ (referencePyramid ∘ sel) := by
    rw [eq]
    exact referencePyramid_independent
  obtain ⟨A,h⟩ := ChartFamily.compact_frames referencePyramid sel hi t s
  refine ⟨A,fun z e x w m f b => h z _ x w m ?_ b⟩
  rwa [eq]

theorem map_children (e : Chart) (v : Fin 5 → X)
    (h : ∀ i, Projection.F e.toLinearMap (referencePyramid i) = v i) (u : X) (j : Fin 5) :
    Projection.F e.toLinearMap ∘ Volume.children referencePyramid u j =
      Volume.children v (Projection.F e.toLinearMap u) j := by
  funext i
  fin_cases j <;> fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · rfl
  · exact h 0
  · exact h 4
  · exact h 3
  · rfl
  · exact h 0
  · rfl
  · exact h 4
  · exact h 1
  · rfl
  · exact h 4
  · exact h 2
  · exact h 3
  · rfl
  · exact h 4
  · exact h 2
  · exact h 1

/-- The displacement point can be chosen rational in an open set even
when the original face has arbitrary real coordinates. -/
theorem Initial.centers (h : Initial η T W) :
    ∃ V, Tets V ∧ ∀ {K : Set X} {F q : ℕ} {Q : Grid K F q},
      Domain K → ∀ (f : Fan Q) (z : Zoom), z.origin = f.z → Normalized η Q z →
      ∀ i r, ∃ x ∈ interior (f.body i), RationalPoint x ∧
        ∀ j, z.apply ∘ Volume.children (orderedBase (Q.quad i) r f.z) x j ∈ V := by
  obtain ⟨A,pa⟩ := pyramid_family h.tets h.scalars
  obtain ⟨U,hu⟩ := Volume.centers
  obtain ⟨V,hv,g⟩ := Volume.controlled_children A hu
  refine ⟨V,hv,?_⟩
  intro K F q Q d f z oz n i r
  let v := orderedBase (Q.quad i) r f.z
  have hi : AffineIndependent ℝ (framePart v) :=
    ordered_independent _ _ d.compact.isClosed f.inside f.visible
      (fun x hx => (Q.skin x).mpr ⟨i,hx⟩)
  obtain ⟨w,e,b,m⟩ := from_reference_pyramid v hi (ordered_cross _ _ _) 1 one_pos
  obtain ⟨wt,t⟩ := h.weights n i r f.z b
  rw [oz] at t
  have ca := pa z e v _ m t wt
  have op : IsOpen (Projection.F e.toLinearMap '' interior U) :=
    Projection.isOpen_image e
      (fun _ a => m.positive (interior_subset (hu.2.2.1 (interior_subset a)))) isOpen_interior
  obtain ⟨_,⟨u,p,rfl⟩,rat⟩ := PolyHex.Rational.open_choice op (hu.2.1.image _)
  refine ⟨_,?_,rat,fun j => ?_⟩
  · have inside := Projection.image_interior_subset e m.positive
      (mem_image_of_mem _ (hu.2.2.1 (interior_subset p)))
    rw [m.hull] at inside
    unfold v at inside
    rw [ordered_body] at inside
    exact inside
  · rw [← map_children e _ m.vertices u j]
    exact g z e m.positive ca u (interior_subset p) j

end PolyHex.Prescribed.Unnumbered.Pairing
