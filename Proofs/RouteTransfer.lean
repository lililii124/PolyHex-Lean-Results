import RegionRoutes

/-!
Re-use of proof terms for a different topological hypothesis.

The two lists below are exhaustive. The atomic substitutions refer to
already proved declarations. In particular finite_separator is replaced
by Puncturable.separator, the theorem in FiniteCut. Only the displayed
dependent declarations are rebuilt. Each new body and its new type go
through the ordinary kernel declaration checker under a fresh name.
The old constants, including Domain and TheoremOne, are left intact.
-/
open Lean in
set_option maxHeartbeats 3200000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let known : Array (Name × Name) := #[
    (`PolyHex.Prescribed.Routed,`PolyHex.Prescribed.Unnumbered.PL.RouteData),
    (`PolyHex.Prescribed.Routed.mk,`PolyHex.Prescribed.Unnumbered.PL.RouteData.mk),
    (`PolyHex.Prescribed.Routed.domain,`PolyHex.Prescribed.Unnumbered.PL.RouteData.domain),
    (`PolyHex.Prescribed.Routed.marking,`PolyHex.Prescribed.Unnumbered.PL.RouteData.marking),
    (`PolyHex.Prescribed.Routed.selection,`PolyHex.Prescribed.Unnumbered.PL.RouteData.selection),
    (`PolyHex.Prescribed.Routed.U,`PolyHex.Prescribed.Unnumbered.PL.RouteData.U),
    (`PolyHex.Prescribed.Routed.r,`PolyHex.Prescribed.Unnumbered.PL.RouteData.r),
    (`PolyHex.Prescribed.Routed.rational,`PolyHex.Prescribed.Unnumbered.PL.RouteData.rational),
    (`PolyHex.Prescribed.Routed.size,`PolyHex.Prescribed.Unnumbered.PL.RouteData.size),
    (`PolyHex.Prescribed.Routed.apex,`PolyHex.Prescribed.Unnumbered.PL.RouteData.apex),
    (`PolyHex.Prescribed.Routed.peaks,`PolyHex.Prescribed.Unnumbered.PL.RouteData.peaks),
    (`PolyHex.Prescribed.Routed.routes,`PolyHex.Prescribed.Unnumbered.PL.RouteData.routes),
    (`PolyHex.Prescribed.Routed.marks,`PolyHex.Prescribed.Unnumbered.PL.RouteData.marks),
    (`PolyHex.Prescribed.Routed.frames,`PolyHex.Prescribed.Unnumbered.PL.RouteData.frames),
    (`PolyHex.Prescribed.Routed.openings,`PolyHex.Prescribed.Unnumbered.PL.RouteData.openings),
    (`PolyHex.Prescribed.Domain,`PolyHex.Prescribed.Unnumbered.PL.Puncturable),
    (`PolyHex.Prescribed.Domain.compact,`PolyHex.Prescribed.Unnumbered.PL.Puncturable.compact),
    (`PolyHex.Prescribed.Domain.solid,`PolyHex.Prescribed.Unnumbered.PL.Puncturable.solid),
    (`PolyHex.Prescribed.Domain.connected,`PolyHex.Prescribed.Unnumbered.PL.Puncturable.connected),
    (`PolyHex.Prescribed.finite_separator,`PolyHex.Prescribed.Unnumbered.PL.Puncturable.separator)]
  let dependent : Array (Name × Name) := #[
    (`PolyHex.PlaneCut.strict_inside,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.PlaneCut.strict_inside),
    (`PolyHex.Prescribed.Compatible.Hat.max_abs,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Compatible.Hat.max_abs),
    (`PolyHex.Prescribed.Compatible.Hat.slide_closed,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Compatible.Hat.slide_closed),
    (`PolyHex.Prescribed.Compatible.irrational_inside,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Compatible.irrational_inside),
    (`PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels.combine_fill,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Peaks.Retained.RouteMarks.Openings.Channels.combine_fill),
    (`PolyHex.Prescribed.Peaks.has_leftover,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Peaks.has_leftover),
    (`PolyHex.Prescribed.PyramidSteps,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.PyramidSteps),
    (`PolyHex.Prescribed.Refined.triangle_facet,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Refined.triangle_facet),
    (`PolyHex.Prescribed.Routed.Parent,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Routed.Parent),
    (`PolyHex.Prescribed.Routed.frustum_bound,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Routed.frustum_bound),
    (`PolyHex.Prescribed.Routed.reframe,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Routed.reframe),
    (`PolyHex.Prescribed.conditions_iff_marks,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.conditions_iff_marks),
    (`PolyHex.Prescribed.frontier_separator,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.frontier_separator),
    ((Name.num `_private.WedgeKernel 0 ++ `PolyHex.Prescribed.two_sides),`PolyHex.Prescribed.Unnumbered.PL.WeakProof.two_sides),
    (`PolyHex.PlaneCut.inside,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.PlaneCut.inside),
    (`PolyHex.Prescribed.Compatible.Hat.roots,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Compatible.Hat.roots),
    (`PolyHex.Prescribed.Compatible.rationalize_slots,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Compatible.rationalize_slots),
    (`PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels.closed_output,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Peaks.Retained.RouteMarks.Openings.Channels.closed_output),
    (`PolyHex.Prescribed.Refined.skin_of_clean,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Refined.skin_of_clean),
    (`PolyHex.Prescribed.Routed.parent_count,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Routed.parent_count),
    (`PolyHex.Prescribed.global_colors,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.global_colors),
    (`PolyHex.Prescribed.peaks_on,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.peaks_on),
    (`PolyHex.Prescribed.wedge_kernel,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.wedge_kernel),
    (`PolyHex.PlaneCut.compact,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.PlaneCut.compact),
    (`PolyHex.PlaneCut.cover,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.PlaneCut.cover),
    (`PolyHex.Prescribed.Compatible.Hat.move,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Compatible.Hat.move),
    (`PolyHex.Prescribed.Compatible.rational_moves,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Compatible.rational_moves),
    (`PolyHex.Prescribed.Refined.compatible,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Refined.compatible),
    (`PolyHex.Prescribed.Refined.local_kernel,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Refined.local_kernel),
    (`PolyHex.Prescribed.Routed.filled,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Routed.filled),
    (`PolyHex.Prescribed.all_peaks_aux,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.all_peaks_aux),
    (`PolyHex.PlaneCut.decompose,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.PlaneCut.decompose),
    (`PolyHex.Prescribed.Compatible.rational_same_size,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Compatible.rational_same_size),
    (`PolyHex.Prescribed.Refined.extra_kernel,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Refined.extra_kernel),
    (`PolyHex.Prescribed.peaks_bound,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.peaks_bound),
    (`PolyHex.CutGrid.Planes.decomposition,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.CutGrid.Planes.decomposition),
    (`PolyHex.Prescribed.Unnumbered.Sweep.remove_one,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Sweep.remove_one),
    (`PolyHex.Prescribed.place_one,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.place_one),
    (`PolyHex.CutGrid.Planes.contact,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.CutGrid.Planes.contact),
    (`PolyHex.CutGrid.Planes.contained,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.CutGrid.Planes.contained),
    (`PolyHex.CutGrid.Planes.finite_keys,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.CutGrid.Planes.finite_keys),
    (`PolyHex.CutGrid.Planes.full_cover,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.CutGrid.Planes.full_cover),
    (`PolyHex.CutGrid.Planes.independent,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.CutGrid.Planes.independent),
    (`PolyHex.CutGrid.Planes.injective,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.CutGrid.Planes.injective),
    (`PolyHex.CutGrid.Planes.rational_points,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.CutGrid.Planes.rational_points),
    (`PolyHex.Prescribed.Unnumbered.OrderedCut.radial,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.OrderedCut.radial),
    (`PolyHex.Prescribed.Unnumbered.Sweep.step,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Sweep.step),
    (`PolyHex.Prescribed.pyramid_steps,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.pyramid_steps),
    (`PolyHex.CutGrid.Planes.cover_all,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.CutGrid.Planes.cover_all),
    (`PolyHex.CutGrid.Planes.prescribed_trace,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.CutGrid.Planes.prescribed_trace),
    (`PolyHex.Prescribed.Unnumbered.OrderedCut.tight_face,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.OrderedCut.tight_face),
    (`PolyHex.Prescribed.Unnumbered.Sweep.finish,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Sweep.finish),
    (`PolyHex.Prescribed.prepare,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.prepare),
    (`PolyHex.CutGrid.Planes.enumerate,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.CutGrid.Planes.enumerate),
    (`PolyHex.Prescribed.Unnumbered.OrderedCut.wall,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.OrderedCut.wall),
    (`PolyHex.Prescribed.Unnumbered.Sweep.linear,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Sweep.linear),
    (`PolyHex.Prescribed.Unnumbered.OrderedCut.code,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.OrderedCut.code),
    (`PolyHex.Prescribed.initial,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.initial),
    (`PolyHex.Prescribed.Unnumbered.OrderedCut.order,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.OrderedCut.order),
    (`PolyHex.Prescribed.finite_exceptions,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.finite_exceptions),
    (`PolyHex.Prescribed.Peaks.agreement,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Peaks.agreement),
    (`PolyHex.Prescribed.Unnumbered.OrderedCut.distinguish,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.OrderedCut.distinguish),
    (`PolyHex.Prescribed.Peaks.spanning_tree,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Peaks.spanning_tree),
    (`PolyHex.Prescribed.Unnumbered.OrderedCut.count,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.OrderedCut.count),
    (`PolyHex.Prescribed.Peaks.retain,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.Peaks.retain),
    (`PolyHex.Prescribed.Unnumbered.OrderedCut.bounded,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.OrderedCut.bounded),
    (`PolyHex.Prescribed.Unnumbered.OrderedCut.initial_bound,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.OrderedCut.initial_bound),
    (`PolyHex.Prescribed.routed_of_compatible,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.routed_of_compatible),
    (`PolyHex.Prescribed.Unnumbered.cubic_compatible,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.cubic_compatible),
    (`PolyHex.Prescribed.routed_rational,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.routed_rational),
    (`PolyHex.Prescribed.construct,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.construct),
    (`PolyHex.Prescribed.construct_joint,`PolyHex.Prescribed.Unnumbered.PL.WeakProof.construct_joint)]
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

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

theorem Puncturable.compare (d : Puncturable K) (G : Grid K F q) (δ : Fin F → Bool) :
    ∃ n, ∃ t : Compatible G δ n, (G.Rational → t.Rational) ∧
      n ≤ (16385 * 4096) * F^3 :=
  WeakProof.cubic_compatible d G δ

theorem Puncturable.construct (d : Puncturable K) (h : Conditions Q) (t : Compatible Q diag T) :
    ∃ M : Output Q, M.H ≤ 385568 * T ∧ (Q.Rational → M.Rational) :=
  WeakProof.construct_joint d h t

end PolyHex.Prescribed.Unnumbered.PL
