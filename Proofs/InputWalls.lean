import TriangleWalls
import VertexSolve
import SampleMean

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {F q : ℕ} {Q : Grid K F q} {w : HexInput}

def half (w : HexInput) (i : Fin w.nf) (b : Bool) : Fin 3 → Point :=
  ![w.point (w.face i 0), w.point (w.face i (if b then 3 else 1)), w.point (w.face i 2)]

def wall (w : HexInput) (i : CutGrid.Index w.nf) :=
  walls (half w i.1.1 i.1.2) i.2

structure Names (Q : Grid K F q) (w : HexInput) where
  face : Fin F ≃ Fin w.nf
  read : ∀ i, w.loop (face i) = (Q.quad i).v

theorem naming (h : Represents w K B) (l : Lists Q B) : Nonempty (Names Q w) := by
  choose f g using fun i => (h.2.2.2.2.1 _).mp (l.all i)
  have bi : Function.Bijective f := by
    constructor
    · intro i j e
      apply Lists.injective Q
      exact (g i).symm.trans ((congrArg w.loop e).trans (g j))
    · intro j
      obtain ⟨i,e⟩ := (l _).mp ((h.2.2.2.2.1 _).mpr ⟨j,rfl⟩)
      exact ⟨i,h.2.2.2.1 ((g i).trans e)⟩
  exact ⟨⟨Equiv.ofBijective f bi,g⟩⟩

namespace Names
variable (N : Names Q w)

def index : CutGrid.Index F ≃ CutGrid.Index w.nf :=
  Equiv.prodCongr (Equiv.prodCongr N.face (Equiv.refl Bool)) (Equiv.refl (Fin 4))

theorem coordinates (i : Fin F) (b) :
    cast ∘ half w (N.face i) b = halfTriple (Q.quad i) false b := by
  have v (k) : cast (w.point (w.face (N.face i) k)) = (Q.quad i).v k :=
    congrFun (N.read i) k
  funext j
  cases b <;> fin_cases j <;> first | exact v 0 | exact v 1 | exact v 2 | exact v 3

noncomputable def planes : CutGrid.Planes Q (fun _ => false) where
  form := fun i => (wall w (N.index i)).linear
  offset := fun i => (wall w (N.index i)).offset
  nz := by
    intro i
    apply walls_nonzero (p:=half w (N.face i.1.1) i.1.2)
    rw [N.coordinates]
    exact half_independent _ _ _
  triangle := by
    rintro ⟨i,b⟩ x
    have hi : AffineIndependent ℝ (cast ∘ half w (N.face i) b) := by
      rw [N.coordinates]
      exact half_independent _ _ _
    have r := walls_criterion hi x
    rw [N.coordinates,half_hull] at r
    exact r
  rational := by
    intro _ i
    let k := wall w (N.index i)
    refine ⟨⟨k.d,rfl⟩,?_⟩
    intro x hx
    choose u hu using hx
    have eq : x = cast u := (funext hu).symm
    exact ⟨k.value u,by rw [eq]; exact (Wall.value_cast k u).symm⟩

end Names
end PolyHex.Prescribed.Unnumbered.RatGeom
