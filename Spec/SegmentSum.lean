import Zonotope

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ}

/-- A translate of the Minkowski sum of closed segments, including
collapsed segments, repeated and oppositely oriented directions. -/
structure SumData (n : ℕ) where
  origin : X
  edge : Fin n → X

namespace SumData

variable (Z : SumData n)

def point (t : Params n) := Z.origin + ∑ j, t j • Z.edge j

def solid : Set X := {x | ∃ t, bounds t ∧ Z.point t = x}

def reduced : Prop :=
  (∀ i, Z.edge i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ a : ℝ, Z.edge i ≠ a • Z.edge j

theorem adjust {t : Params n} (h : bounds t) (j : Fin n) {a : ℝ} (m : a ∈ Icc (0:ℝ) 1) :
    Z.point t + (a-t j) • Z.edge j ∈ Z.solid := by
  let u := t + Pi.single j (a-t j)
  refine ⟨u,?_,?_⟩
  · intro k
    by_cases e : k = j
    · subst k
      change t j + (Pi.single j (a-t j) : Params n) j ∈ Icc (0:ℝ) 1
      rw [Pi.single_eq_same,add_comm,sub_add_cancel]
      exact m
    simpa only [u,Pi.add_apply,Pi.single_eq_of_ne e,add_zero] using h k
  simp only [point,u,Pi.add_apply,add_smul,Finset.sum_add_distrib,add_assoc]
  rw [Finset.sum_eq_single j (f := fun k => (Pi.single j (a-t j) : Params n) k • Z.edge k)]
  · simp
  · intro i _ r
    simp [Pi.single_eq_of_ne r]
  · simp

end SumData

def IsSegmentSum (K : Set X) (n : ℕ) : Prop := ∃ Z : SumData n, Z.solid = K

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono
