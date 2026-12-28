import SixRows
import SeamRigidity
import FiveObstruction
import FlatBicuboid

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads Lift
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}

/-- No convexity assumption on the solid or exposedness condition on
the prescribed panels. -/
theorem warped_seven_general (d : Domain K) (s : Surface K B)
    (p : WarpedBicuboid B) (m : Mesh K B C) : 7 ≤ C.card := by
  have lower := Incidences.warped_six s p m
  by_contra! n
  have six : C.card = 6 := by omega
  have ten : B.card = 10 := by
    obtain ⟨v,b,_⟩ := p
    exact bicuboid_card ⟨v,b⟩
  obtain ⟨A,D,t⟩ := Across.six_hubs s m ten six
  obtain ⟨L,g⟩ := t.forms s m
  have r := g.rise s m t
  obtain ⟨_,u,e⟩ := r.panel_values d s m
  obtain ⟨f,a,z⟩ := seam_rigid s p u
  exact Across.six_no_row s m ten six r f a
    (fun U x b c => (e U x b).symm.trans (z _ c))

theorem small_iff_planar (a : Admissible K B) {v : RingVertex → X} (p : PanelList B v) :
    (∃ C, Mesh K B C ∧ C.card ≤ 6) ↔
      ¬ AffineIndependent ℝ (fun j : Fin 4 => v (1,j)) := by
  constructor
  · rintro ⟨C,m,n⟩ w
    have t := warped_seven_general a.1 a.2.1 ⟨v,p,w⟩ m
    omega
  intro dep
  obtain ⟨C,m,n⟩ := (planar_bicuboid a v p dep).1
  exact ⟨C,m,by omega⟩

end PolyHex.Prescribed.Unnumbered
