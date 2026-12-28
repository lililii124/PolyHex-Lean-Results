import LinkExchange
import Gluing

namespace PolyHex.Prescribed.Unnumbered.Links
open Gluing.Counts RealWeights
variable {E T U : Type}

def corners : Fin 4 → Edge := ![(0,4),(21,24),(4,5),(21,25)]

theorem cornerStep (i : Fin 4) : cycleStep (corners i) (corners (i+1)) = true := by
  obtain ⟨a,b,c,d⟩ := table_cycle
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem cornerZero : ∀ i, corners i ∈ zeroEdges pyramidColor PA := by decide

/-- A copy of the kept, balanced tetrahedra of PA in an assembled graph.
The local zero edges are required to remain distinct in the copy. -/
def ContainsPA (ends : T → Bool → E) : Prop :=
  ∃ f : Edge → E, Set.InjOn f {e | e ∈ zeroEdges pyramidColor PA} ∧
    ∀ x y, cycleStep x y = true → ∃ t b, ends t b = f x ∧ ends t (!b) = f y

theorem circuit_of_pa {ends : T → Bool → E} (pa : ContainsPA ends) : Circuit ends := by
  classical
  obtain ⟨f,inj,h⟩ := pa
  choose t b hb using fun i => h _ _ (cornerStep i)
  have iv : Function.Injective (f ∘ corners) := by
    intro i j eq
    exact (by decide : ∀ i j, corners i = corners j → i = j) i j
      (inj (cornerZero i) (cornerZero j) eq)
  refine ⟨f ∘ corners,t,iv,?_,fun i => ⟨b i, hb i⟩⟩
  intro i j eq
  obtain ⟨x,y⟩ := hb i
  rw [eq] at x y
  rcases (by decide : ∀ u v : Bool, u = v ∨ u = !v) (b i) (b j) with e|e
  · rw [e] at x
    exact iv (x.symm.trans (hb j).1)
  · rw [e] at x
    rw [e,Bool.not_not] at y
    have p : i = j + 1 := iv (x.symm.trans (hb j).2)
    have q : i + 1 = j := iv (y.symm.trans (hb j).1)
    exact (by decide : ∀ i j : Fin 4, i = j+1 → i+1 = j → i = j) i j p q

theorem with_pa [Fintype E] (D : Data E T U) (connected : Connected D.ends)
    (pa : ContainsPA D.ends) (links : ∀ e, Nonempty (Walk D e))
    (w : E → Bool → Positive) (a : U → Positive) : Consistent D w a :=
  synchronized D connected (circuit_of_pa pa) links w a

end PolyHex.Prescribed.Unnumbered.Links
