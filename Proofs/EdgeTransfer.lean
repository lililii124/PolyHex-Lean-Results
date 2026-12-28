import OneReflex
import EmbeddedMesh

/- Both hypotheses abstracted by this proof transfer are explicit.
The geometric inputs are the same as in OneReflex. Puncturable supplies
finite-point removal in place of manifold charts. Every replacement on
the first list has already been proved. Every theorem in the second
list has its transformed proof checked as a new declaration. -/
open Lean in
set_option maxHeartbeats 3200000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let known : Array (Name × Name) := #[
    (`PolyHex.Prescribed.Domain,`PolyHex.Prescribed.Unnumbered.PL.Puncturable),
    (`PolyHex.Prescribed.Domain.solid,`PolyHex.Prescribed.Unnumbered.PL.Puncturable.solid),
    (`PolyHex.Prescribed.Domain.compact,`PolyHex.Prescribed.Unnumbered.PL.Puncturable.compact),
    (`PolyHex.Prescribed.Domain.connected,`PolyHex.Prescribed.Unnumbered.PL.Puncturable.connected),
    (`PolyHex.Prescribed.finite_separator,`PolyHex.Prescribed.Unnumbered.PL.Puncturable.separator),
    (`PolyHex.Prescribed.initial,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.initial),
    (`PolyHex.Prescribed.Refined.local_kernel,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Refined.local_kernel),
    (`PolyHex.Prescribed.finite_exceptions,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.finite_exceptions)]
  let dependent : Array (Name × Name) := #[
    (`PolyHex.Prescribed.Unnumbered.Unbent.seats_at,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.seats_at),
    (`PolyHex.Prescribed.convex_kernel,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.convex_kernel),
    (`PolyHex.Prescribed.Unnumbered.Unbent.Seats.inside,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.Seats.inside),
    (`PolyHex.Prescribed.Unnumbered.Unbent.drift,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.drift),
    (`PolyHex.Prescribed.Unnumbered.Unbent.same,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.same),
    (`PolyHex.Prescribed.Unnumbered.Unbent.slide,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.slide),
    (`PolyHex.Prescribed.Unnumbered.Unbent.edge_slide,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.edge_slide),
    (`PolyHex.Prescribed.Unnumbered.Unbent.grid_edge,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.grid_edge),
    (`PolyHex.Prescribed.Unnumbered.Unbent.avoid_side,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.avoid_side),
    (`PolyHex.Prescribed.Unnumbered.Unbent.flat,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.flat),
    (`PolyHex.Prescribed.Unnumbered.Unbent.local_off,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.local_off),
    (`PolyHex.Prescribed.Unnumbered.Unbent.finite_bad,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.finite_bad),
    (`PolyHex.Prescribed.Unnumbered.Unbent.local_kernel,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.local_kernel),
    (`PolyHex.Prescribed.Unnumbered.Unbent.shadow,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.shadow),
    (`PolyHex.Prescribed.Unnumbered.Unbent.from_anchor,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.from_anchor),
    (`PolyHex.Prescribed.Unnumbered.Unbent.all_visible,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.all_visible),
    (`PolyHex.Prescribed.Unnumbered.Unbent.convex_of_finite,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.convex_of_finite),
    (`PolyHex.Prescribed.Unnumbered.reflex_zero_iff_convex,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.reflex_zero_iff_convex),
    (`PolyHex.Prescribed.Unnumbered.Unbent.Seats.exclude,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.Seats.exclude),
    (`PolyHex.Prescribed.Unnumbered.Unbent.unblocked,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.unblocked),
    (`PolyHex.Prescribed.Unnumbered.Unbent.reflex_at,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.reflex_at),
    (`PolyHex.Prescribed.Unnumbered.Unbent.locate,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.locate),
    (`PolyHex.Prescribed.Unnumbered.Unbent.based,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.based),
    (`PolyHex.Prescribed.Unnumbered.Unbent.kernel_of_clear,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.kernel_of_clear),
    (`PolyHex.Prescribed.Unnumbered.one_reflex_kernel,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.one_reflex_kernel)]
  let env ← getEnv
  let mut dict : Std.HashMap Name Name := {}
  for (n,m) in known do
    unless env.contains n && env.contains m do throwError "Unknown input {n} or {m}"
    dict := dict.insert n m
  for (n,m) in dependent do
    let some c := env.find? n | throwError "Missing input {n}"
    let rewriteTerm (e : Expr) := e.replace fun t =>
      match t with
      | .const key us => (dict[key]?).map fun p => .const p us
      | _ => none
    let ty := rewriteTerm c.type
    match c with
    | .thmInfo a =>
      addDecl <| .thmDecl { name := m, levelParams := a.levelParams, type := ty, value := rewriteTerm a.value }
    | .defnInfo a =>
      addDecl <| .defnDecl { name := m, levelParams := a.levelParams, type := ty, value := rewriteTerm a.value, hints := a.hints, safety := .safe }
    | _ => throwError "Unexpected declaration kind {n}"
    dict := dict.insert n m
    logInfo m!"Rebuilt {m} from {n}"
