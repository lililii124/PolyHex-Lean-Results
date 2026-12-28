import BoundaryTools
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

open Parity
local infixl:65 " ⊕₂ " => addBit

/-- The sets may be curved. Only their vertices are labelled. -/
structure Atlas (S : Set X) (I : Type) where
  patch : I → Set X
  vert : I → Set X
  closed : ∀ i, IsClosed (patch i)
  finite : ∀ i, (vert i).Finite
  cover : ∀ x, x ∈ S ↔ ∃ i, x ∈ patch i
  common : ∀ x ∈ S, ∃ v, ∀ i, x ∈ patch i → v ∈ vert i
  transfer : ∀ i j, ∀ x ∈ vert i, x ∈ patch j → x ∈ vert j
  label : I → X → Bool
  agree : ∀ i j, ∀ x ∈ vert i, ∀ y ∈ vert i, x ∈ vert j → y ∈ vert j →
    label i x ⊕₂ label i y = label j x ⊕₂ label j y

def SphereQuestion (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ K B, Domain K → Surface K B →
    Nonempty (↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1)) →
    B.card % 2 = 0 → ∃ C, Mesh K B C

def FaceSum {F q : ℕ} (Q : Grid K F q) (b : Fin q → Bool) (f : Fin F) : Bool :=
  b (Q.face_edge f 0) ⊕₂ b (Q.face_edge f 1) ⊕₂
    b (Q.face_edge f 2) ⊕₂ b (Q.face_edge f 3)

def ExactBoundaryBits {F q : ℕ} (Q : Grid K F q) : Prop :=
  ∀ b : Fin q → Bool, (∀ f, FaceSum Q b f = false) →
    ∃ c : X → Bool, ∀ j, c (Q.edges j).1 ⊕₂ c (Q.edges j).2 = b j
end PolyHex.Prescribed.Unnumbered
