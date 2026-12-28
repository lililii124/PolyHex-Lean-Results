import TableCycle

namespace PolyHex.Prescribed.Unnumbered.Links
open RealWeights

/-- Four links in a cycle. Each has two terminal cells and three triangles.
The two end weights are prescribed independently. -/
def ring : Data (Fin 4) (Fin 4) (Fin 4 × Fin 3) where
  ends t b := if b then t + 1 else t
  different := by decide
  triangle t b v := if b then (t+1,if v then 1 else 0) else (t,if v then 2 else 1)
  owner := Prod.fst
  cell := by decide
  fixed u := u.2 ≠ 1

theorem ring_connected : Connected ring.ends := by
  intro s ne room
  by_contra miss
  have closed (e) (h : e ∈ s) : e+1 ∈ s := by
    by_contra n
    exact miss ⟨e,false,h,n⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy⟩ := room
  have path : ∀ i j : Fin 4, j = i ∨ j = i+1 ∨ j = i+1+1 ∨ j = i+1+1+1 := by decide
  rcases path x y with rfl|rfl|rfl|rfl
  · exact hy hx
  · exact hy (closed x hx)
  · exact hy (closed _ (closed x hx))
  · exact hy (closed _ (closed _ (closed x hx)))

theorem ring_walk (e : Fin 4) : Nonempty (Walk ring e) := by
  refine ⟨⟨2,fun j => (e,j),![e-1,e],![true,false],fun _ => false,?_,?_,?_,?_,?_,?_⟩⟩
  · revert e
    decide
  · revert e
    decide
  · revert e
    decide
  · revert e
    decide
  · intro i j h ne
    exact False.elim (ne (congrArg Prod.snd h))
  · intro i h
    exact (by decide : ∀ i : Fin (2+1), i ≠ 1 → i = 0 ∨ i = Fin.last 2) i h

theorem ring_weights (w : Fin 4 → Bool → Positive) (a : Fin 4 × Fin 3 → Positive) :
    Consistent ring w a :=
  synchronized ring ring_connected ⟨id,id,Function.injective_id,Function.injective_id,
    fun _ => ⟨false,rfl,rfl⟩⟩ ring_walk w a

end PolyHex.Prescribed.Unnumbered.Links
