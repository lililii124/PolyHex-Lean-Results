import EdgeTransfer
import FanTest

/- Proofs for a puncturable region. The proof terms here depend on no
manifold projection. Each source theorem and each of the required
earlier replacements is identified by its full name. -/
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
    (`PolyHex.Prescribed.finite_exceptions,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.finite_exceptions),
    (`PolyHex.Prescribed.Unnumbered.Unbent.same,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.same),
    (`PolyHex.Prescribed.Unnumbered.Unbent.from_anchor,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.from_anchor),
    (`PolyHex.Prescribed.Unnumbered.Unbent.locate,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.locate),
    (`PolyHex.Prescribed.Unnumbered.Unbent.kernel_of_clear,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.kernel_of_clear)]
  let dependent : Array (Name × Name) := #[
    (`PolyHex.Prescribed.Unnumbered.Unbent.dilate,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.dilate),
    (`PolyHex.Prescribed.Unnumbered.Unbent.outside_prefix,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.outside_prefix),
    (`PolyHex.Prescribed.Unnumbered.Unbent.beyond_iff,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.beyond_iff),
    (`PolyHex.Prescribed.Unnumbered.Unbent.beyond_open,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.beyond_open),
    (`PolyHex.Prescribed.Unnumbered.Unbent.exclude_by_exit,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.exclude_by_exit),
    (`PolyHex.Prescribed.Unnumbered.Unbent.reflex_open,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.reflex_open),
    (`PolyHex.Prescribed.Unnumbered.Unbent.reached,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.Unbent.reached),
    (`PolyHex.Prescribed.Unnumbered.reflex_rays_iff,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.reflex_rays_iff),
    (`PolyHex.Prescribed.Unnumbered.kernel_iff_reflex_rays,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.kernel_iff_reflex_rays),
    (`PolyHex.Prescribed.Unnumbered.fan_kernel,`PolyHex.Prescribed.Unnumbered.PL.EdgeProof.fan_kernel)]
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
