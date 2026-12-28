import Atlas
import CompatibleRefinement
import CleanGrid
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

structure HexInput where
  nv : ℕ
  nf : ℕ
  point : Fin nv → Fin 3 → ℚ
  face : Fin nf → Fin 4 → Fin nv

def HexInput.xyz (w : HexInput) (i : Fin w.nv) : X := fun k => w.point i k
def HexInput.loop (w : HexInput) (i : Fin w.nf) : Tuple := w.xyz ∘ w.face i

def Represents (w : HexInput) (K : Set X) (B : Finset Tuple) : Prop :=
  Domain K ∧ Surface K B ∧ Function.Injective w.xyz ∧ Function.Injective w.loop ∧
  (∀ v, v ∈ B ↔ ∃ i, w.loop i = v) ∧ (∀ a, ∃ i j, w.face i j = a)

def ValidInput (w : HexInput) : Prop := ∃ K B, Represents w K B

def Decides (f : HexInput → Bool) : Prop :=
  ∀ w K B, Represents w K B → (f w = true ↔ ∃ C, Mesh K B C)

variable {F q N : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

/-- All ordered triples include the degenerate ones to impose the zero loop convention. -/
structure ClosedBits (t : Compatible Q diag N) (φ : X → X → Bool) : Prop where
  symm : ∀ x y, φ x y = φ y x
  original : ∀ j, φ (Q.edges j).1 (Q.edges j).2 = true
  diagonal : ∀ f, let k : Fin 4 := if diag f then 1 else 0
                  φ ((Q.quad f).v k) ((Q.quad f).v (k+2)) = false
  triangle : ∀ i a b c, Around φ (t.vertices i a) (t.vertices i b) (t.vertices i c)

def GF2Stage (t : Compatible Q diag N) : Prop :=
  (∃ φ, ClosedBits t φ) ↔ Singular.EvenBoundaries K Q.edges
end PolyHex.Prescribed.Unnumbered
