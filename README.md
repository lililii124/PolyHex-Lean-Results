# PolyHex Lean Results

Lean 4 proofs for boundary-preserving hexahedral meshing, with explicit size bounds, mesh quality certificates, and independent kernel replay.

The results concern three-dimensional solids embedded in real space. Each mesh must preserve every quadrilateral on the prescribed boundary, including coplanar seams. The [theorem index](RESULTS.md) links to the proof sources. The [Lean client](CheckOpenProblems.lean) records precise hypotheses and conclusions.

See the [open problems and verification status](PROGRESS.md) for the outstanding proofs and the scope of the later checks.

## Results by problem

| Problem | Scope of the result |
| --- | --- |
| [Warped bicuboids](Proofs/SevenGeneral.lean) | Every valid bicuboid admits a filling. A nonplanar waist forces at least seven cells in every filling. For convex bicuboids a [construction](Proofs/ReducedConsequences.lean) gives at most 161,080 cells. |
| [Subdivided cubes](Proofs/ReducedConsequences.lean) | At most 644,320 cells suffice for any valid cube subdivision with an even number of faces and at most 40 faces. This bound is uniform over vertex positions. |
| [Topological and geometric meshing](Proofs/GeometricToTopological.lean) | The two existence criteria agree on the same solid with the same boundary under the definitions in [TopologicalMesh](Spec/TopologicalMesh.lean). |
| [Reflex edges and mesh size](Proofs/ReflexHex.lean) | A [strict kernel point](Proofs/StrictKernelReduced.lean) gives an exact construction with 16,108 cells per boundary face for even face count. The general bound linear in face count plus squared reflex-edge count remains open here. |
| [Quadrangulated spheres](Proofs/SphereCycles.lean) | Face boundaries generate the required cycles. An even quadrangulation on an admissible solid with spherical boundary admits a filling. For a bare embedded piecewise-linear sphere, the [case with at most one reflex edge](Proofs/BareKernel.lean) includes construction of a ball. The arbitrary embedded case remains open here. |
| [Scaled Jacobian](Proofs/RegularFamily.lean) | For each fixed positive normalized determinant margin, a uniform positive quality bound holds across the corresponding convex family, with a linear cell bound on the same mesh. [A counterexample](Proofs/QualityObstruction.lean) rules out a universal positive bound across all fillable convex six-face inputs. |
| [Convex lifts](Proofs/BoundaryHeights.lean) | A coherent lift gives both a regular filling and an almost cubical four-polytope. The constructions cover [planar-waist bicuboids](Proofs/FlatBicuboid.lean) and [finite segment sums](Proofs/ZonoResult.lean) under the input hypotheses. General existence remains open here. |
| [Deciding existence](Proofs/QuickMachine.lean) | On valid rational boundary encodings, the executable decision procedure agrees with geometric mesh existence. The [bit-cost model](Proofs/BitMachine.lean) bounds the number of steps by a polynomial in the encoded length. Correctness assumes the input represents a valid solid and surface. |

## Simply connected solids

The [upstream theorem](https://github.com/lililii124/PolyHex-/blob/c07c27daaeaea42295f0750513aee43f4dd8599e/supplements/topp27/lean/TOPP27.lean) says that a solid meeting the domain, surface, and simple connectivity hypotheses admits a mesh exactly when the number of boundary quadrilaterals is even. The check client applies the theorem and the geometric statements directly. [VertexLinks](Proofs/VertexLinks.lean) uses the upstream lemma `Topp.smallerKernel` to restrict a local visibility condition to a neighborhood.

## Verification

The [reproduction guide](REPLAY.md) gives the Lean 4.14.0 toolchain, source revisions, and a command for a fresh build. [Spec](Spec) and [Proofs](Proofs) share a flat module namespace.

This snapshot passed independent kernel replay of **1,009 modules**. They comprise 519 modules from [PolyHex v1.2.0](https://github.com/lililii124/PolyHex-/tree/8fe17ddfab4b0023354323992360499fb28b931d), 23 modules from the upstream supplement, and 467 modules here including the client. The client checks **625 named entries**, including upstream interfaces. The replay used the previously compiled development objects after checking their hashes and a freshly compiled client. A clean rebuild of this full snapshot is still outstanding.

The [earlier snapshot](https://github.com/lililii124/PolyHex-Lean-Results/tree/db4139f312f890beabc082d7e036670b01d00141) records a source build from empty project output, resumed after an interruption, and a separate replay of 570 modules.

- [Module order](audit/modules.txt), [source hashes](audit/sources.json), and [object hashes](audit/objects.json)
- [Independent replay program](OpenReplay.lean), [replay trace](audit/trace.log), and [replay summary](audit/results.json)
- [Axiom report](audit/entries.tsv) with the transitive axiom set restricted to `Classical.choice`, `Quot.sound`, and `propext`
