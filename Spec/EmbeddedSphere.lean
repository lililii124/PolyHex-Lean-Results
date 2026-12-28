import SphereCubification
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace PL
open CubeExample (cube)

def carrier (B : Finset Tuple) := {x | ∃ v ∈ B, x ∈ body v}

def FiniteAffine (S : Set X) (f : X → X) : Prop :=
  ∃ I : Set (Set X), I.Finite ∧ (∀ x, x ∈ S ↔ ∃ A ∈ I, x ∈ A) ∧
    ∀ A ∈ I, (∃ V : Set X, V.Finite ∧ A = convexHull ℝ V) ∧
      ∃ l : X →ᵃ[ℝ] X, EqOn f l A

def PLIso (S T : Set X) : Prop :=
  ∃ f g : X → X, ContinuousOn f S ∧ ContinuousOn g T ∧ MapsTo f S T ∧ MapsTo g T S ∧
    InvOn g f S T ∧ FiniteAffine S f ∧ FiniteAffine T g

/-- Only the embedded complex is supplied. No region or filling is part of this type. -/
structure Sphere (B : Finset Tuple) : Prop where
  strict : ∀ v ∈ B, StrictPlanar v
  meet : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → Contact v (body v ∩ body w)
  twice : ∀ E, (∃ v ∈ B, ∃ j, side v j = E) →
    ∃ v ∈ B, ∃ w ∈ B, v ≠ w ∧ ∀ z ∈ B, (∃ j, side z j = E) ↔ z = v ∨ z = w
  piecewise : PLIso (frontier cube) (carrier B)

def Ball (K : Set X) := PLIso cube K

def Extension (B : Finset Tuple) : Prop :=
  ∃ e : X ≃ₜ X, e '' frontier cube = carrier B ∧
    FiniteAffine cube e ∧ FiniteAffine (e '' cube) e.symm

def SchoenfliesTarget : Prop := ∀ B, Sphere B → Extension B

def EmbeddedTarget : Prop :=
  ∀ B, Sphere B → B.card % 2 = 0 → ∃ K, Domain K ∧ Surface K B ∧ Ball K ∧ ∃ C, Mesh K B C
end PL
end PolyHex.Prescribed.Unnumbered
