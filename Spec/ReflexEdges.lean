import BoundarySpec
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

noncomputable section
open scoped Classical

def rawEdges (B : Finset Tuple) : Finset (Set X) :=
  B.biUnion (fun v => Finset.univ.image (fun i : Fin 4 => ({v i,v (i+1)} : Set X)))

/-- Midpoint slice orthogonal to the actual input segment in Euclidean coordinates. -/
def crossSection (K : Set X) (x y : X) (r : ℝ) : Set X :=
  let m := (1/2:ℝ) • (x+y)
  K ∩ (Metric.ball m r ∩ {z | ∑ j, (y j - x j) * (z j - m j) = 0})

def Reflex (K : Set X) (e : Set X) : Prop :=
  ∃ x y : X, x ≠ y ∧ e = {x,y} ∧ ∃ r : ℝ, 0 < r ∧
    ∀ s : ℝ, 0 < s → s ≤ r → ¬ Convex ℝ (crossSection K x y s)

def reflexCount (K : Set X) (B : Finset Tuple) : ℕ :=
  ((rawEdges B).filter (Reflex K)).card

def ReflexTetTarget : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∀ K B, Domain K → Surface K B →
    ∃ δ T, Triangulation K B δ T ∧ T.card ≤ a * (B.card + reflexCount K B ^ 2)

def ReflexHexTarget : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ K B, Domain K → Surface K B → Cycles K B →
    ∃ C, Mesh K B C ∧ C.card ≤ b * (B.card + reflexCount K B ^ 2)
end
end PolyHex.Prescribed.Unnumbered
