# Theorem index

The [check client](CheckOpenProblems.lean) applies these results and prints their types and axioms. The [audit table](audit/entries.tsv) gives fully qualified names. Below, names in the namespace `PolyHex.Prescribed.Unnumbered` omit that prefix. A conditional theorem establishes the stated implication. Its hypotheses still have to be supplied.

| Module | Checked declarations |
| --- | --- |
| [AlmostCubical](Proofs/AlmostCubical.lean) | `Lift.facets`, `Lift.lift_to_polytope`, `Lift.Prism.quad_iso`, `Lift.Prism.build`, `Lift.degenerate_or_negative`, `Lift.flat_cell`, `Lift.from_regular`, `Lift.four_of_three` |
| [Bicuboid](Proofs/Bicuboid.lean) | `bicuboid_card`, `bicuboid_coloring`, `bicuboid_fill`, `warped_bicuboid_exists`, `bicuboid_convex_bound`, `bicuboid_bound_of_reduction` |
| [BoundaryTools](Proofs/BoundaryTools.lean) | `mesh_iff_cycles`, `mesh_of_even_bipartite`, `kernel_tets` |
| [CompatibleSize](Proofs/CompatibleSize.lean) | `edge_count`, `convex_reflex_count`, `compatible_kernel_size` |
| [CornerSeparation](Proofs/CornerSeparation.lean) | `SJ.Sign.cut_star`, `SJ.Sign.rigid` |
| [DecideHex](Proofs/DecideHex.lean) | `TetTable.decide_given_tets` |
| [EdgeSubdivision](Proofs/EdgeSubdivision.lean) | `Subdivision.exists_route`, `Subdivision.paths`, `Subdivision.split_iff`, `Subdivision.mesh_iff_split`, `Subdivision.Table.encode`, `Subdivision.Table.decide_refined`, `Subdivision.available`, `Subdivision.correct_with` |
| [Elimination](Proofs/Elimination.lean) | `Elim.correct`, `Elim.feasible_iff` |
| [FacetImages](Proofs/FacetImages.lean) | `FacetChart.image_face` |
| [GeometricToTopological](Proofs/GeometricToTopological.lean) | `geometric_to_topological`, `topological_iff_geometric` |
| [HexCost](Proofs/HexCost.lean) | `Elim.counted_spec`, `Elim.certificate_length` |
| [HexGF2](Proofs/HexGF2.lean) | `encode_rational`, `hex_gf2_iff`, `mesh_iff_gf2`, `Represents.spec` |
| [IdentifyRegion](Proofs/IdentifyRegion.lean) | `surface_unique`, `Represents.unique_input` |
| [JacobianBound](Proofs/JacobianBound.lean) | `SJ.Bounds.scaled_bound`, `SJ.Bounds.complete`, `SJ.Bounds.Rational.test_iff`, `SJ.Bounds.Rational.sound`, `SJ.Bounds.Rational.exists_test` |
| [JacobianBoxes](Proofs/JacobianBoxes.lean) | `SJ.Bounds.column_edges` |
| [LiftCertificate](Proofs/LiftCertificate.lean) | `Lift.vertex_iff`, `Lift.warped_system` |
| [LiftVertices](Proofs/LiftVertices.lean) | `Lift.from_vertices`, `Lift.strict_from_vertices`, `Lift.six_input`, `Lift.ordinary` |
| [PlanarJacobian](Proofs/PlanarJacobian.lean) | `SJ.Sign.directed`, `SJ.Sign.nonsingular`, `planar_hex_positive`, `mesh_positive`, `regular_instance_bound` |
| [PLBall](Proofs/PLBall.lean) | `PL.from_extension`, `PL.cube_sphere`, `PL.reduce_schoenflies`, `PL.Star.ambient`, `PL.Star.extension`, `PL.Star.cubification`, `PL.Star.example_skin` |
| [QualityAngle](Proofs/QualityAngle.lean) | `SJ.affine_line`, `SJ.bad_angle` |
| [QualityObstruction](Proofs/QualityObstruction.lean) | `no_uniform_sj`, `no_quality_constant` |
| [ReflexHex](Proofs/ReflexHex.lean) | `kernel_reflex_bound`, `reflex_hex_of_tets`, `sphere_reflex_of_tets`, `locally_convex_not_reflex`, `Aperture.flat_seam`, `Aperture.reentrant_section`, `Aperture.reflex_iff_angle` |
| [RegularQuality](Proofs/RegularQuality.lean) | `SJ.regular_nonempty`, `SJ.regular_size` |
| [SphereChart](Proofs/SphereChart.lean) | `Radial.kernel_sphere` |
| [SphereCubification](Proofs/SphereCubification.lean) | `convex40_uniform`, `cube40_uniform`, `sphere_surface_fill`, `kernel_even_bound`, `sphere_surface_cycles`, `cube40_example` |
| [SphereCycles](Proofs/SphereCycles.lean) | `sphere_face_span`, `sphere_cycles` |
| [SubdividedCube](Proofs/SubdividedCube.lean) | `convex_size_of_cycles`, `convex_bound_if_feasible`, `cube_not_unbounded`, `cube40_of_reduction` |
| [TetEncoding](Proofs/TetEncoding.lean) | `table_exists`, `table_test_cube`, `checkRadial_iff`, `coded_cube` |
| [TopologicalEquivalence](Proofs/TopologicalEquivalence.lean) | `topological_to_cycles`, `topological_to_geometric`, `no_topological_counterexample` |
| [WarpedExample](Proofs/WarpedExample.lean) | `Warp.rational_warped_input`, `Warp.example_mesh` |
