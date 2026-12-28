# Open problems and verification status

The [theorem index](RESULTS.md) covers every named entry in the published replay. The statements below specify what remains to be proved. They are research targets.

## Mesh size in terms of reflex edges

The [strict kernel construction](Proofs/StrictKernelReduced.lean) gives a linear bound when a strict kernel point exists and the face count is even. [ReflexHex](Proofs/ReflexHex.lean) reduces the general estimate to a compatible tetrahedralization estimate.

The missing estimate must use one constant for all legal inputs. Write F for the original quadrilateral count and r for the number of original undirected edges with interior angle strictly greater than π. Coplanar seams contribute zero. The tetrahedral route requires at most a(F + r²) tetrahedra with no extra boundary vertices. The hexahedral target requires at most b(F + r²) cells whenever the parity conditions hold. See [ReflexTetTarget and ReflexHexTarget](Spec/ReflexEdges.lean). The general estimates remain open here.

## Filling an embedded quadrangulated sphere

[SphereCubification](Proofs/SphereCubification.lean) gives the mesh when the solid is supplied. [BareKernel](Proofs/BareKernel.lean) handles a sphere with at most one reflex edge. For an arbitrary [embedded PL sphere](Spec/EmbeddedSphere.lean) with even face count, the missing step is to produce a solid with that exact boundary and a piecewise-linear homeomorphism to the cube. An ambient extension as in `PL.SchoenfliesTarget` would suffice by [PLBall](Proofs/PLBall.lean). Simple connectivity of a given solid alone does not supply this construction.

## Regular fillings and almost cubical polytopes

[BoundaryHeights](Proofs/BoundaryHeights.lean) relates coherent lifts, regular lifts, and four-dimensional realizations. [FlatBicuboid](Proofs/FlatBicuboid.lean) and [ZonoResult](Proofs/ZonoResult.lean) provide special cases. It remains to construct a coherent lift for every admissible convex input, with the prescribed coordinates and all true facets. See [SchlegelTarget and FourTarget](Spec/SchlegelLift.lean). An ordinary mesh on its own supplies no such lift.

## Verification checkpoints

| Scope | Evidence |
| --- | --- |
| [Source-built snapshot](https://github.com/lililii124/PolyHex-Lean-Results/tree/db4139f312f890beabc082d7e036670b01d00141) | A build starting from empty project output, resumed after an interruption, and an independent kernel replay of 570 modules. |
| [Published replay](audit/results.json) | Independent kernel replay of 1,009 modules with 625 named checks. This run reused compiled development objects. A clean build of the expanded collection is outstanding. |
| Later local work | A client checking 854 entries compiled successfully. Its separate 1,103-module replay was still pending at publication. Those additional entries are excluded from this snapshot. |

The later work includes bounds under a directional visibility hypothesis and lower bounds on interior cells in regular fillings. These results have narrower hypotheses than the general questions above.
