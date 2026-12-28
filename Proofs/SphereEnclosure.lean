import ShadowReturn
import ClosedBodyUnique
import PuncturedSolid

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads Winding
variable {K : Set X} {B : Finset Tuple}

theorem Sphere.enclosure (s : Sphere B) :
    ∃! K, IsCompact K ∧ closure (interior K) = K ∧ frontier K = carrier B := by
  obtain ⟨_,Q,_⟩ := s.surface.grid
  obtain ⟨p⟩ := choose_apex Q
  obtain ⟨P⟩ := planes p
  have e := P.exact_skin.trans s.skin
  refine ⟨p.region,⟨p.compact,p.regular,e⟩,?_⟩
  rintro K ⟨c,r,f⟩
  obtain ⟨G⟩ := CutGrid.make Q (fun _ => false)
  apply equal_regions G.form G.offset ⟨c,r⟩ ⟨p.compact,p.regular⟩ (f.trans e.symm) G.nz
  intro w h
  exact G.on_frontier w (s.skin.symm.subset (f.subset h))

theorem Sphere.enclosed_eq (s : Sphere B) (c : IsCompact K)
    (r : closure (interior K) = K) (e : frontier K = carrier B) : enclosed B = K := by
  obtain ⟨A,_,unique⟩ := s.enclosure
  refine Subset.antisymm ?_ (subset_sUnion_of_mem (show K ∈ {D | ClosedBody D ∧
    frontier D = carrier B} from ⟨⟨c,r⟩,e⟩))
  rintro x hx
  obtain ⟨D,⟨d,f⟩,h⟩ := mem_sUnion.mp hx
  exact ((unique D ⟨d.compact,d.solid,f⟩).trans (unique K ⟨c,r,e⟩).symm).subset h

theorem Sphere.puncturable (s : Sphere B) :
    Puncturable (enclosed B) ∧ Surface (enclosed B) B := by
  obtain ⟨K,⟨c,r,e⟩,_⟩ := s.enclosure
  rw [s.enclosed_eq c r e]
  have h : Nonempty (↥(frontier K) ≃ₜ Pairing.Shell) := by
    rw [e,← s.skin]
    exact s.home
  obtain ⟨φ⟩ := h
  have pre (T : Set X) (fin : T.Finite) : IsPreconnected (K \ T) :=
    pass_to_solid c (small fin) (shell_minus φ fin)
  have m : (frontier K).Nonempty := by
    rw [e]
    obtain ⟨f⟩ := iso_home s.piecewise
    obtain ⟨x,n⟩ := nonempty_frontier_iff.mpr
      ⟨CubeExample.domain.connected.nonempty,CubeExample.domain.compact.ne_univ⟩
    exact ⟨_,(f ⟨x,n⟩).property⟩
  exact ⟨⟨c,⟨m.mono c.isClosed.frontier_subset,by simpa using pre ∅ finite_empty⟩,r,pre⟩,
    ⟨s.strict,s.meet,s.twice,fun x => Set.ext_iff.mp e x⟩⟩

theorem Sphere.manifold_iff (s : Sphere B) :
    (∃ K, Domain K ∧ Surface K B) ↔ Manifold (enclosed B) := by
  constructor
  · rintro ⟨K,d,t⟩
    rw [s.enclosed_eq d.compact d.solid (Set.ext fun x => t.skin x)]
    exact d.manifold
  intro man
  obtain ⟨c,t⟩ := s.puncturable
  exact ⟨_,⟨c.compact,c.connected,c.solid,man⟩,t⟩

end PolyHex.Prescribed.Unnumbered.PL
