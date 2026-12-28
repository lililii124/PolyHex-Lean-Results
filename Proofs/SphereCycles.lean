import SpherePath
import GridBits
import CycleHomology

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

open Parity
local infixl:65 " ⊕₂ " => addBit
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F q : ℕ}

theorem sphere_exact (d : Domain K) (Q : Grid K F q)
    (e : ↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1)) :
    ExactBoundaryBits Q := by
  intro b closed
  by_cases empty : IsEmpty (Fin F)
  · refine ⟨fun _ => false,fun j => ?_⟩
    obtain ⟨i,_⟩ := Q.side j
    exact (empty.false i).elim
  obtain ⟨i⟩ := not_isEmpty_iff.mp empty
  obtain ⟨z,hz⟩ := GridBits.removed Q i
  obtain ⟨δ,hδ,f,hs,hc,edge⟩ := GridBits.edge_cost Q (Radial.frontier_compact d) b closed
  obtain ⟨c,prop⟩ := Radial.edge_potential e z hδ hs hc
  have steps (j) := prop (Q.edges j).1 (Q.edges j).2 (by
    obtain ⟨k,_,sub⟩ := Q.side j
    exact fun x hx => (Q.skin x).mpr ⟨k,sub.1 hx⟩) (hz j)
  choose N h using steps
  let n := Finset.univ.sup N
  exact ⟨c n,fun j => (h j n (Finset.le_sup (Finset.mem_univ j))).trans (edge j n)⟩

/-- Row j of the mod-two boundary operator, evaluated independently on every face. -/
def faceIncidence (Q : Grid K F q) (j : Fin q) (i : Fin F) :=
  FaceSum Q (Boundary.point j) i

def edgeWord (rows : List (Fin q)) (k : Fin q) := total rows (fun j => Boundary.point j k)

theorem edgeWord_eval (rows : List (Fin q)) (v : Fin q → Bool) :
    dot (edgeWord rows) v = total rows v := by
  induction rows with
  | nil => exact TriangleSystem.dot_zero v
  | cons r rs ih =>
    change dot (fun i => Boundary.point r i ⊕₂ edgeWord rs i) v = v r ⊕₂ total rs v
    rw [TriangleSystem.dot_add,TriangleSystem.dot_point,ih]

theorem edgeWord_sum (Q : Grid K F q) (rows : List (Fin q)) (i : Fin F) :
    FaceSum Q (edgeWord rows) i = total rows (fun j => faceIncidence Q j i) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [total,← ih]
    let a := Boundary.point r
    let b := edgeWord rs
    exact (by decide : ∀ x y z w p q t u : Bool,
      (x ⊕₂ p) ⊕₂ (y ⊕₂ q) ⊕₂ (z ⊕₂ t) ⊕₂ (w ⊕₂ u) =
      (x ⊕₂ y ⊕₂ z ⊕₂ w) ⊕₂ (p ⊕₂ q ⊕₂ t ⊕₂ u))
      (a (Q.face_edge i 0)) (a (Q.face_edge i 1)) (a (Q.face_edge i 2)) (a (Q.face_edge i 3))
      (b (Q.face_edge i 0)) (b (Q.face_edge i 1)) (b (Q.face_edge i 2)) (b (Q.face_edge i 3))

open Singular.F2 in
theorem cycle_eval (Q : Grid K F q) (hc : IsClosed K) (v : Fin q → Bool)
    (h : Q.IsCycle (selectedEdges v)) (c : X → Bool) :
    dot v (fun j => c (Q.edges j).1 ⊕₂ c (Q.edges j).2) = false := by
  have z := (Q.isCycle_iff_kernel hc v).mp h
  have a : atPoints c (boundary₁ (Q.edgeChain hc v)) = 0 := by rw [z,map_zero]
  rw [at_boundary,Grid.edgeChain,test_edges _ (ends_directed _)] at a
  simp only [Singular.F2.ends,Singular.line,sub_zero,sub_self,zero_smul,one_smul,
    zero_add,add_zero] at a
  have zero (b : Bool) : Singular.F2.bit b = 0 ↔ b = false := by cases b <;> decide
  exact (zero _).mp a

/-- Every cycle, including a disconnected union, is a sum of full quadrilateral rims. -/
theorem sphere_face_span (d : Domain K) (Q : Grid K F q)
    (e : ↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1)) (v : Fin q → Bool)
    (h : Q.IsCycle (selectedEdges v)) :
    ∃ faces : Fin F → Bool, ∀ j, dot (faceIncidence Q j) faces = v j := by
  apply (solvable_iff_no_odd_certificate (faceIncidence Q) v).mpr
  rintro ⟨rows,zero,odd⟩
  obtain ⟨c,hc⟩ := sphere_exact d Q e (edgeWord rows)
    (fun i => (edgeWord_sum Q rows i).trans (zero i))
  have a := cycle_eval Q d.compact.isClosed v h c
  rw [funext hc] at a
  have flip : dot v (edgeWord rows) = dot (edgeWord rows) v := by
    rw [dot_as_parity,dot_as_parity]
    simp only [Bool.and_comm]
  rw [flip,edgeWord_eval,odd] at a
  contradiction

open scoped Classical in
theorem sphere_cycles (d : Domain K)
    (e : ↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1))
    (T : Finset (Set X)) (edges : ∀ u ∈ T, Edge B u) (even : Unordered.EvenDegrees T)
    {q : ℕ} (Q : Grid K B.card q) (h : Lists Q B) :
    ∃ faces : Fin B.card → Bool, ∀ j, dot (faceIncidence Q j) faces =
      decide (Q.edgePair j ∈ T) := by
  classical
  have sub : T ⊆ Q.unorderedEdges := fun u hu => (h.edges u).mp (edges u hu)
  obtain ⟨a,rfl⟩ := (Q.pair_subsets T).mp sub
  have cyc := (Q.evenDegrees_pairs a).mp even
  apply sphere_face_span d Q e
  have eq : selectedEdges (fun j => decide (Q.edgePair j ∈ a.map Q.edgePair)) = a := by
    ext j
    simp [mem_selectedEdges]
  rwa [eq]
end PolyHex.Prescribed.Unnumbered
