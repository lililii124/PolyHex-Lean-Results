import PLBall

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

open Parity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F q : ℕ}

/- The finite marked-path proof from SphereCycles uses only compactness
here. The carrier itself will serve as the closed set in this argument. -/
theorem compact_exact (d : IsCompact K) (Q : Grid K F q)
    (e : ↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1)) :
    ExactBoundaryBits Q := by
  intro b closed
  by_cases empty : IsEmpty (Fin F)
  · refine ⟨fun _ => false,fun j => ?_⟩
    obtain ⟨i,_⟩ := Q.side j
    exact (empty.false i).elim
  obtain ⟨i⟩ := not_isEmpty_iff.mp empty
  obtain ⟨z,hz⟩ := GridBits.removed Q i
  obtain ⟨δ,hδ,f,hs,hc,edge⟩ := GridBits.edge_cost Q (d.of_isClosed_subset isClosed_frontier d.isClosed.frontier_subset) b closed
  obtain ⟨c,prop⟩ := Radial.edge_potential e z hδ hs hc
  have steps (j) := prop (Q.edges j).1 (Q.edges j).2 (by
    obtain ⟨k,_,sub⟩ := Q.side j
    exact fun x hx => (Q.skin x).mpr ⟨k,sub.1 hx⟩) (hz j)
  choose N h using steps
  let n := Finset.univ.sup N
  exact ⟨c n,fun j => (h j n (Finset.le_sup (Finset.mem_univ j))).trans (edge j n)⟩

theorem compact_span (d : IsCompact K) (Q : Grid K F q)
    (e : ↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1)) (v : Fin q → Bool)
    (h : Q.IsCycle (selectedEdges v)) :
    ∃ faces : Fin F → Bool, ∀ j, dot (faceIncidence Q j) faces = v j := by
  apply (solvable_iff_no_odd_certificate (faceIncidence Q) v).mpr
  rintro ⟨rows,zero,odd⟩
  obtain ⟨c,hc⟩ := compact_exact d Q e (edgeWord rows)
    (fun i => (edgeWord_sum Q rows i).trans (zero i))
  have a := cycle_eval Q d.isClosed v h c
  rw [funext hc] at a
  have flip : dot v (edgeWord rows) = dot (edgeWord rows) v := by
    rw [dot_as_parity,dot_as_parity]
    simp only [Bool.and_comm]
  rw [flip,edgeWord_eval,odd] at a
  contradiction

open scoped Classical in
theorem compact_cycles (d : IsCompact K)
    (e : ↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1))
    (T : Finset (Set X)) (edges : ∀ u ∈ T, Edge B u) (even : Unordered.EvenDegrees T)
    {q : ℕ} (Q : Grid K B.card q) (h : Lists Q B) :
    ∃ faces : Fin B.card → Bool, ∀ j, dot (faceIncidence Q j) faces =
      decide (Q.edgePair j ∈ T) := by
  classical
  have sub : T ⊆ Q.unorderedEdges := fun u hu => (h.edges u).mp (edges u hu)
  obtain ⟨a,rfl⟩ := (Q.pair_subsets T).mp sub
  have cyc := (Q.evenDegrees_pairs a).mp even
  apply compact_span d Q e
  have eq : selectedEdges (fun j => decide (Q.edgePair j ∈ a.map Q.edgePair)) = a := by
    ext j
    simp [mem_selectedEdges]
  rwa [eq]

end PolyHex.Prescribed.Unnumbered.PL
