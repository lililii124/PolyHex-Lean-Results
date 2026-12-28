import StrictKernelReduced
import SeamRigidity
import HubHeights
import SixNeighbors
import FiveObstruction

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads Lift
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}

theorem six_coherent (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (m : Mesh K B C) (b : B.card = 10) (n : C.card = 6) : ∃ f, Coherent K C f := by
  obtain ⟨_,_,t⟩ := Across.six_hubs s m b n
  exact t.coherent d s cv m

theorem warped_seven (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (p : WarpedBicuboid B) (m : Mesh K B C) : 7 ≤ C.card := by
  have lower := Incidences.warped_six s p m
  by_contra! low
  have w := p
  obtain ⟨v,b,_⟩ := p
  obtain ⟨_,r⟩ := six_coherent d s cv m (bicuboid_card ⟨v,b⟩) (by omega)
  have t := (warped_coherent_input d s w m r).2.1
  omega

theorem warped_range (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (p : WarpedBicuboid B) :
    (∀ C, Mesh K B C → 7 ≤ C.card) ∧ ∃ C, Mesh K B C ∧ C.card ≤ 161080 := by
  refine ⟨fun _ m => warped_seven d s cv p m,?_⟩
  obtain ⟨v,b,_⟩ := p
  exact bicuboid_reduced_bound d s cv ⟨v,b⟩

theorem warped_sample_lower (m : Mesh Warp.solid Warp.skin C) : 7 ≤ C.card :=
  warped_seven Warp.domain Warp.surface Warp.cv Warp.warped m

end PolyHex.Prescribed.Unnumbered
