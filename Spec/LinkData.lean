import ZeroGraph
import LinkRatios
namespace PolyHex.Prescribed.Unnumbered.Links
open RealWeights
variable {E T U : Type}

/-- E indexes zero edges, T indexes terminal tetrahedra, U indexes shared triangles.
For fixed t and b, t's side b is a zero edge and the last Boolean identifies
one endpoint of the opposite zero edge. -/
structure Data (E T U : Type) where
  ends : T → Bool → E
  different : ∀ t, ends t false ≠ ends t true
  triangle : T → Bool → Bool → U
  owner : U → E
  cell : ∀ t b v, owner (triangle t b v) = ends t b
  fixed : U → Prop

/-- A traversal of a link as an interval or as a cut circle.
The vertex map can only identify the first and last vertices.
Only these vertices can carry prescribed singleton weights. -/
structure Walk (D : Data E T U) (e : E) where
  n : ℕ
  point : Fin (n+1) → U
  tet : Fin n → T
  edge : Fin n → Bool
  direction : Fin n → Bool
  incident : ∀ i, D.ends (tet i) (edge i) = e
  before : ∀ i, point i.castSucc = D.triangle (tet i) (edge i) (direction i)
  after : ∀ i, point i.succ = D.triangle (tet i) (edge i) (!(direction i))
  covers : ∀ t b, D.ends t b = e → ∃ i, tet i = t ∧ edge i = b
  only : ∀ i j, point i = point j → i ≠ j →
    (i = 0 ∨ i = Fin.last n) ∧ (j = 0 ∨ j = Fin.last n)
  marked : ∀ i, D.fixed (point i) → i = 0 ∨ i = Fin.last n

def Equation (D : Data E T U) (w : E → Bool → Positive) (h : U → Positive)
    (t : T) (b : Bool) : Prop :=
  (h (D.triangle t b false)).val / (w (D.ends t (!b)) false).val =
    (h (D.triangle t b true)).val / (w (D.ends t (!b)) true).val

def piece (D : Data E T U) (w : E → Bool → Positive) (h : U → Positive)
    (t : T) : Weights.Piece Positive :=
  ⟨⟨w (D.ends t false) false,w (D.ends t false) true⟩,
    ⟨w (D.ends t true) false,w (D.ends t true) true⟩,
    ⟨h (D.triangle t false false),h (D.triangle t false true)⟩,
    ⟨h (D.triangle t true false),h (D.triangle t true true)⟩⟩

/-- The graph and link hypotheses are deliberately separate from the
weight constraints. The two weight functions on the right are inputs. -/
def Consistent (D : Data E T U) (w : E → Bool → Positive) (a : U → Positive) : Prop :=
  ∃ h : U → Positive, (∀ u, D.fixed u → h u = a u) ∧
    ∀ t, Weights.Admits arithmetic (piece D w h t)

end PolyHex.Prescribed.Unnumbered.Links
