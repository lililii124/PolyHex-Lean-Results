import QualityCharts
import UniformAssembly

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads

/-- Both the shape family and the quality threshold are chosen before the input. -/
theorem regular_normal_forms (η : ℝ) (pos : 0 < η) :
    ∃ S, SJ.Shapes S ∧ ∀ K B, SJ.Regular η K B →
      ∃ C, Mesh K B C ∧ C.card = 16108 * B.card ∧ ∃ z, SJ.Controlled S z C := by
  obtain ⟨T,W,t,w,u,g⟩ := SJ.Volume.bounds (half_pos pos)
  have initial : Pairing.Initial (η/2) T W := ⟨t,w,u,g⟩
  obtain ⟨A,B,V,v,c⟩ := initial.charts
  obtain ⟨S,s,f⟩ := Pairing.Plan.uniform_on_frames A B v
  refine ⟨S,s,?_⟩
  intro K P r
  obtain ⟨q,Q,l⟩ := r.2.1.grid
  obtain ⟨fan,z,oz,n⟩ := Pairing.normalized_fan pos l r
  obtain ⟨o⟩ := Pairing.schedule Q r.1 (convex_kernel r.1 r.2.2.1) r.2.2.2.1
  obtain ⟨p,D,h⟩ := c r.1 fan o z oz n
  obtain ⟨C,m,a,b⟩ := f (p:=p) D z l r.1 r.2.2.2.1 h
  exact ⟨C,m,a,z,b⟩

theorem regular_count_quality (η : ℝ) (pos : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ K B, SJ.Regular η K B →
      ∃ C, Mesh K B C ∧ C.card = 16108 * B.card ∧ SJ.Good C r := by
  obtain ⟨S,s,f⟩ := regular_normal_forms η pos
  obtain ⟨r,hr,g⟩ := s.bound
  refine ⟨r,hr,fun K B h => ?_⟩
  obtain ⟨C,m,a,c⟩ := f K B h
  exact ⟨C,m,a,g C c⟩

theorem regular_family_quality : SJ.RegularTarget := by
  intro η pos _
  obtain ⟨r,hr,g⟩ := regular_count_quality η pos
  refine ⟨r,hr,16108,fun K B h => ?_⟩
  obtain ⟨C,m,a,c⟩ := g K B h
  exact ⟨C,m,a.le,c⟩

end PolyHex.Prescribed.Unnumbered
