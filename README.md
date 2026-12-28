# PolyHex Lean Results

Lean 4 proofs for boundary-preserving hexahedral meshing, with explicit size bounds, mesh quality certificates, and independent kernel replay.

The results concern three-dimensional solids embedded in real space. Each mesh must preserve every quadrilateral on the prescribed boundary, including coplanar seams. The [theorem index](RESULTS.md) links to the proof sources. The [Lean client](CheckOpenProblems.lean) records precise hypotheses and conclusions.

## Results by problem

| Problem | What the proofs establish |
| --- | --- |
| [Warped bicuboids](Proofs/Bicuboid.lean) | Every valid bicuboid admits a filling, even with a nonplanar waist. The convex case needs at most 7,711,360 hexahedra. A [rational example](Proofs/WarpedExample.lean) witnesses the warped case. |
| [Subdivided cubes](Proofs/SphereCubification.lean) | A valid cube subdivision with an even number of faces and at most 40 faces admits a filling with at most 30,845,440 cells. This bound is uniform over vertex positions. |
| [Topological and geometric meshing](Proofs/GeometricToTopological.lean) | The two existence criteria agree on the same solid with exactly the same prescribed boundary. |
| [Reflex edges and mesh size](Proofs/ReflexHex.lean) | A strict kernel point gives a size bound. The general estimate in terms of faces and squared reflex-edge count is conditional on a compatible tetrahedralization bound. |
| [Quadrangulated spheres](Proofs/PLBall.lean) | An even quadrangulation on a given admissible solid with spherical boundary admits a filling. The radial piecewise-linear case also supplies the solid. |
| [Scaled Jacobian](Proofs/QualityObstruction.lean) | Even fillable convex six-face inputs admit no common positive quality bound. [Finite rational certificates](Proofs/JacobianBound.lean) verify bounds on individual meshes. |
| [Convex lifts](Proofs/AlmostCubical.lean) | A suitable regular lift on a fixed mesh yields a four-dimensional polytope. The existence of such a lift for every admissible input remains open here. |
| [Deciding existence](Proofs/DecideHex.lean) | Given a compatible tetrahedralization, the linear system over the two-element field decides feasibility. The cost analysis in this snapshot assumes the auxiliary data. |

## Verification

Follow the [reproduction instructions](REPLAY.md) to check the source inventory or rebuild the proofs and replay the kernel.

The source build used Lean 4.14.0 and [PolyHex v1.2.0](https://github.com/lililii124/PolyHex-/tree/8fe17ddfab4b0023354323992360499fb28b931d). It started with an empty project object directory and resumed from verified objects after an interruption. A separate [kernel replay](OpenReplay.lean) passed for 519 upstream modules and 51 additions including the client. The extension has 643 theorem declarations, including auxiliary results. The client checks 103 named entries.

[Definitions](Spec) and [proofs](Proofs) share a flat Lean module namespace. The [module order](audit/modules.txt), [source hashes](audit/sources.json), [object hashes](audit/objects.json), [replay trace](audit/trace.log), [summary](audit/results.json), and [axiom report](audit/entries.tsv) document the run. Its transitive axiom set was `Classical.choice`, `Quot.sound`, and `propext`.

## Related work

The [simply connected case](https://github.com/lililii124/PolyHex-/tree/c07c27daaeaea42295f0750513aee43f4dd8599e/supplements/topp27) is maintained in PolyHex. For a simply connected solid satisfying the domain and surface hypotheses, a mesh exists exactly when the number of prescribed boundary quadrilaterals is even.
