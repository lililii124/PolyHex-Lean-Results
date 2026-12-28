import PlanarJacobian

namespace PolyHex.Prescribed.Unnumbered.SJ
open Cubical Set HexSupport CubeExample
noncomputable section

abbrev Nodes := Corner → X

/-- A compact set of ordered corners consisting entirely of legal physical cells.
The orientation is free. -/
def Shapes (S : Set Nodes) : Prop :=
  IsCompact S ∧ ∀ p ∈ S, ∃ A : HexCell, A.corner = p

structure Zoom where
  origin : X
  factor : ℝ
  pos : 0 < factor

def Zoom.apply (z : Zoom) (x : X) : X := z.factor • (x - z.origin)

def Zoom.nodes (z : Zoom) (p : Nodes) : Nodes := z.apply ∘ p

def CellQuality (r : ℝ) (S : Set X) : Prop :=
  ∃ A : HexCell, A.body = S ∧ Oriented A.corner ∧ ∀ x ∈ cube, r ≤ scaled A.corner x

def Controlled (S : Set Nodes) (z : Zoom) (C : Finset (Set X)) : Prop :=
  ∀ A ∈ C, ∃ c : HexCell, c.body = A ∧ z.nodes c.corner ∈ S

def RegularShapes : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ S : Set Nodes, Shapes S ∧ ∃ b : ℕ,
    ∀ K B, Regular η K B → ∃ C, Mesh K B C ∧ C.card ≤ b * B.card ∧
      ∃ z, Controlled S z C

end
end PolyHex.Prescribed.Unnumbered.SJ
