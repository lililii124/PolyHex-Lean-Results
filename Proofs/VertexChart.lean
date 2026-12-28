import Puncture

/- Puncture proves the relative chart lemma before applying it to
global separation. We need the local conclusion itself. The declaration
below is an alias, with its entire proof term the baseline theorem. -/
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let n := Name.num `_private.Puncture 0 ++ `PolyHex.Prescribed.punctured_chart
  let some (.thmInfo info) := (← getEnv).find? n | throwError "missing chart theorem"
  addDecl <| .thmDecl {
    name := `PolyHex.Prescribed.Unnumbered.Lift.Across.punctured
    levelParams := info.levelParams
    type := info.type
    value := .const n (info.levelParams.map Level.param) }

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical
variable {K : Set X}

/-- All points in a sufficiently small neighborhood, except the
center, can be joined within the original neighborhood while also
avoiding the given finite set of exceptions. -/
theorem chart_away (d : Domain K) {x : X} (k : x ∈ K) {W E : Set X}
    (o : IsOpen W) (h : x ∈ W) (fin : E.Finite) :
    ∃ R T : Set X, IsOpen R ∧ x ∈ R ∧ (R ∩ K) \ {x} ⊆ T ∧
      T ⊆ (W ∩ K) \ E ∧ IsPreconnected T := by
  have a := o.inter (fin.diff {x}).isClosed.isOpen_compl
  have z : x ∈ W ∩ (E \ {x})ᶜ := ⟨h,fun f => f.2 rfl⟩
  obtain ⟨R,T,u,b,c,t,p⟩ := punctured d.manifold k a z
  refine ⟨R,T,u,b,c,?_,p⟩
  intro y hy
  obtain ⟨⟨⟨yW,n⟩,yK⟩,yx⟩ := t hy
  exact ⟨⟨yW,yK⟩,fun yE => n ⟨yE,yx⟩⟩

end PolyHex.Prescribed.Unnumbered.Lift.Across
