import Atlas
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

open CubeExample (cube corner)

structure CurvedCell where
  map : X → X
  cont : ContinuousOn map cube
  inj : InjOn map cube

def CurvedCell.region (A : CurvedCell) := A.map '' cube
def CurvedCell.site (A : CurvedCell) (u : Corner) := A.map (corner u)
def CurvedCell.arc (A : CurvedCell) (u v : Corner) :=
  A.map '' segment ℝ (corner u) (corner v)

def CurvedCell.link (A : CurvedCell) (x y : X) (S : Set X) : Prop :=
  ∃ u v, Adj u v ∧ A.site u = x ∧ A.site v = y ∧ A.arc u v = S

/-- A regular common subcomplex, specified by image sets, not identical parameter maps. -/
structure TopoTable {K : Set X} {F q : ℕ} (Q : Grid K F q) (H I : ℕ) where
  tile : Fin H → CurvedCell
  cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ (tile i).region
  separate : ∀ i j, i ≠ j → Disjoint (interior (tile i).region) (tile j).region
  meet : ∀ i j, ∃ S, Convex ℝ S ∧ IsExtreme ℝ cube S ∧
    (tile i).region ∩ (tile j).region = (tile i).map '' S
  vertices : ∀ i j x, x ∈ range (tile i).site → x ∈ (tile j).region → x ∈ range (tile j).site
  edges : ∀ i j u v, Adj u v → (tile i).site u ∈ (tile j).region →
    (tile i).site v ∈ (tile j).region →
    (tile j).link ((tile i).site u) ((tile i).site v) ((tile i).arc u v)
  inc : Necessity.FacetIncidences H I F
  face : Fin (I+F) → Set X
  distinct : Function.Injective face
  facets : ∀ i k, face (inc.slot i k) = (tile i).map '' CubeExample.side k
  outer : ∀ f, face (Fin.natAdd I f) = (Q.quad f).body
  boundary : ∀ j, face j ⊆ frontier K ↔ I ≤ j.val
  corners : ∀ x, (x ∈ frontier K ∧ ∃ i, x ∈ range (tile i).site) ↔
    ∃ f, x ∈ range (Q.quad f).v
  arcs : ∀ x y S, ((∃ i, (tile i).link x y S) ∧ S ⊆ frontier K) ↔
    (∃ j, TriangleSystem.Joins (Q.edges j) x y) ∧ S = segment ℝ x y

def TopologicalFill (K : Set X) (B : Finset Tuple) : Prop :=
  ∃ F q, ∃ Q : Grid K F q, Lists Q B ∧ ∃ H I, Nonempty (TopoTable Q H I)

def TopologicalTarget : Prop :=
  ∀ K B, Domain K → Surface K B → (TopologicalFill K B ↔ ∃ C, Mesh K B C)
end PolyHex.Prescribed.Unnumbered
