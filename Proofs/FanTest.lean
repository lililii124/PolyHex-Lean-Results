import RayCriterion
import OneReflex

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p : X}

/-- Any number of reflex edges is allowed. Their closed segments
must all pass through p, for example at their common endpoint. -/
def ReflexFan (K : Set X) (B : Finset Tuple) (p : X) : Prop :=
  ∀ x y, Edge B {x,y} → Reflex K {x,y} → p ∈ segment ℝ x y

theorem fan_kernel (d : Domain K) (s : Surface K B) (k : p ∈ K)
    (v : LocalKernel K p) (fan : ReflexFan K B p) : HasKernel K := by
  obtain ⟨V,W,o,a,u,b,see⟩ := v
  have inside : W ⊆ interior K := interior_maximal
    (fun z h => see p ⟨a,k⟩ z h (right_mem_segment _ _ _)) u
  have ne := Nonempty.of_closure (show (closure W).Nonempty from ⟨p,b⟩)
  refine Unbent.kernel_of_clear d s u ne inside ?_
  intro w hw x y orig r
  obtain ⟨z,hz,open'⟩ := mem_closure_iff.mp
    (segment_subset_closure_openSegment (fan x y orig r)) V o a
  have skin : z ∈ frontier K := by
    obtain ⟨_,G,l⟩ := s.grid
    obtain ⟨j,_,t⟩ := Finset.mem_map.mp ((l.edges _).mp orig)
    change ({(G.edges j).1,(G.edges j).2} : Set X) = {x,y} at t
    apply Unbent.edge_skin (Q := G) (a := j)
    rcases Set.pair_eq_pair_iff.mp t with ⟨i,h⟩|⟨i,h⟩
    · rwa [i,h]
    rwa [i,h,openSegment_symm]
  exact ⟨z,open',W,⟨skin,u,ne,V,o,hz,see⟩,hw⟩

theorem tested_tets (d : Domain K) (s : Surface K B)
    (h : ReflexRays K B p) (δ : Tuple → Bool) :
    ∃ T, Triangulation K B δ T ∧ T.card = 2 * B.card :=
  kernel_tets d s ((kernel_iff_reflex_rays d s).mpr ⟨p,h⟩) δ

theorem tested_hex (d : Domain K) (s : Surface K B) (h : ReflexRays K B p)
    (even : B.card % 2 = 0) : ∃ C, Mesh K B C ∧ C.card = 16108 * B.card :=
  strict_kernel_count d s ((kernel_iff_reflex_rays d s).mpr ⟨p,h⟩) even

theorem fan_bound (d : Domain K) (s : Surface K B) (k : p ∈ K) (v : LocalKernel K p)
    (fan : ReflexFan K B p) :
    (∀ δ, ∃ T, Triangulation K B δ T ∧ T.card = 2 * B.card) ∧
      (B.card % 2 = 0 → ∃ C, Mesh K B C ∧ C.card = 16108 * B.card) :=
  ⟨kernel_tets d s (fan_kernel d s k v fan),strict_kernel_count d s (fan_kernel d s k v fan)⟩

end PolyHex.Prescribed.Unnumbered
