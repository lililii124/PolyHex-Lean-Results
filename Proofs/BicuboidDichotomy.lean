import FlatBicuboid
import WarpRigidity
import FiveObstruction
import StrictKernelReduced

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

/-- Coplanarity of the four middle vertices decides whether a two-cell fill exists under the
    true-facet hypothesis. Both sides refer to the original coordinates. -/
theorem bicuboid_two_iff (a : Lift.Admissible K B) {v : RingVertex → X} (p : PanelList B v) :
    (∃ C, Mesh K B C ∧ C.card = 2) ↔
      ¬ AffineIndependent ℝ (fun j : Fin 4 => v (1,j)) :=
  ⟨fun ⟨_,m,n⟩ => Incidences.small_shared a.2.1 m p n.le,
    fun dep => (Lift.planar_bicuboid a v p dep).1⟩

theorem bicuboid_small_iff (a : Lift.Admissible K B) (p : Bicuboid B) :
    (∃ C, Mesh K B C ∧ C.card < 6) ↔ ¬ WarpedBicuboid B := by
  constructor
  · rintro ⟨C,m,n⟩ w
    exact n.not_le (Incidences.warped_six a.2.1 w m)
  intro h
  obtain ⟨v,b⟩ := p
  obtain ⟨C,m,n⟩ := (bicuboid_two_iff a b).mpr (fun i => h ⟨v,b,i⟩)
  exact ⟨C,m,by omega⟩

theorem warped_interval (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (w : WarpedBicuboid B) :
    (∀ C, Mesh K B C → 6 ≤ C.card) ∧ ∃ C, Mesh K B C ∧ C.card ≤ 161080 := by
  refine ⟨fun _ m => Incidences.warped_six s w m,?_⟩
  obtain ⟨v,b,_⟩ := w
  exact bicuboid_reduced_bound d s cv ⟨v,b⟩

theorem warped_small_obstruction (a : Lift.Admissible K B) (w : WarpedBicuboid B)
    {C} (m : Mesh K B C) (n : C.card < 10) :
    (¬ ∃ h, Lift.Coherent K C h) ∧ ¬ Lift.Across.Forest C := by
  have no : ¬ ∃ h, Lift.Coherent K C h := by
    rintro ⟨_,r⟩
    exact n.not_le (Lift.warped_free_lower a w m r).1
  exact ⟨no,fun f => no (Lift.Across.forest_coherent a.1 a.2.2.1 m f)⟩

end PolyHex.Prescribed.Unnumbered
