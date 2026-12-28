# Theorem index

The [check client](CheckOpenProblems.lean) applies these results and prints their types and axioms. The [audit table](audit/entries.tsv) gives fully qualified names. Below, names in the namespace `PolyHex.Prescribed.Unnumbered` omit that prefix. A conditional theorem establishes the stated implication. Its hypotheses still have to be supplied.

| Module | Checked declarations |
| --- | --- |
| [ActualPanels](Proofs/ActualPanels.lean) | `Lift.true_facets_of_extreme`, `Lift.warped_admissible` |
| [AffineBand](Proofs/AffineBand.lean) | `Lift.Band.saturated` |
| [AffineBoundary](Proofs/AffineBoundary.lean) | `Lift.Coherent.normalize`, `Lift.Aff.through_four` |
| [AlmostCubical](Proofs/AlmostCubical.lean) | `Lift.facets`, `Lift.lift_to_polytope`, `Lift.Prism.quad_iso`, `Lift.Prism.build`, `Lift.degenerate_or_negative`, `Lift.flat_cell`, `Lift.from_regular`, `Lift.four_of_three` |
| [BallChart](Proofs/BallChart.lean) | `PL.cube_chart_iff`, `PL.sphere_chart_iff`, `PL.chart_target_iff`, `PL.chart_example` |
| [BallDomain](Proofs/BallDomain.lean) | `PL.PLIso.domain`, `PL.Ball.domain` |
| [BallReduction](Proofs/BallReduction.lean) | `PL.embedded_iff` |
| [BandAllocation](Proofs/BandAllocation.lean) | `Installed.close` |
| [BandClosure](Proofs/BandClosure.lean) | `Pairing.Plan.installed`, `Pairing.Plan.assembled` |
| [BandFaces](Proofs/BandFaces.lean) | `Lift.Band.mix_face`, `Lift.Band.faces` |
| [BareColor](Proofs/BareColor.lean) | `PL.Sphere.rims`, `PL.Sphere.color`, `PL.Sphere.for_region` |
| [BareKernel](Proofs/BareKernel.lean) | `PL.Sphere.few_kernel`, `PL.Sphere.kernel_domain`, `PL.Sphere.kernel_extension`, `PL.Sphere.few_ball`, `PL.Sphere.convex_iff`, `PL.Sphere.few_tets`, `PL.sphere_cubification_few`, `PL.Sphere.few_example` |
| [BaseFamily](Proofs/BaseFamily.lean) | `SJ.Volume.bounds` |
| [BeltCrossing](Proofs/BeltCrossing.lean) | `Lift.Belt.Layout.separate` |
| [BeltHeights](Proofs/BeltHeights.lean) | `Lift.Belt.Layout.propagate`, `Lift.Belt.Layout.one_belt` |
| [BeltPair](Proofs/BeltPair.lean) | `Lift.Belt.Layout.pair` |
| [BeltPlanes](Proofs/BeltPlanes.lean) | `Lift.Belt.Layout.section_eq` |
| [BeltValence](Proofs/BeltValence.lean) | `ring_step`, `panel_steps`, `Bicuboid.four`, `PL.Sphere.bicuboid` |
| [BeltValenceExample](Proofs/BeltValenceExample.lean) | `Warp.degree_four` |
| [BeltVertices](Proofs/BeltVertices.lean) | `Lift.Belt.Layout.diagonal_inside` |
| [BendCount](Proofs/BendCount.lean) | `Bend.unique`, `Bend.count`, `Bend.realized` |
| [BendExample](Proofs/BendExample.lean) | `Bend.surface`, `Bend.sphere`, `Bend.extension` |
| [BendLocal](Proofs/BendLocal.lean) | `Bend.nonconvex` |
| [BendMap](Proofs/BendMap.lean) | `Bend.domain` |
| [BendPieces](Proofs/BendPieces.lean) | `Bend.ball` |
| [Bicuboid](Proofs/Bicuboid.lean) | `bicuboid_card`, `bicuboid_coloring`, `bicuboid_fill`, `warped_bicuboid_exists`, `bicuboid_convex_bound`, `bicuboid_bound_of_reduction` |
| [BicuboidDichotomy](Proofs/BicuboidDichotomy.lean) | `bicuboid_two_iff`, `bicuboid_small_iff`, `warped_interval`, `warped_small_obstruction` |
| [BitMachine](Proofs/BitMachine.lean) | `CPU.word_capacity`, `CPU.bitRun_value`, `encoded_hex_correct`, `all_encoded_cost`, `decide_hex_polytime` |
| [BoundaryAlgorithm](Proofs/BoundaryAlgorithm.lean) | `RatGeom.run_correct`, `decide_hex_correct`, `decides` |
| [BoundaryCode](Proofs/BoundaryCode.lean) | `Wire.roundtrip`, `Wire.injective`, `Wire.digits` |
| [BoundaryHeights](Proofs/BoundaryHeights.lean) | `Lift.Coherent.level`, `Lift.Coherent.side_bound`, `Lift.coherent_iff`, `Lift.almost_iff_coherent` |
| [BoundaryMachine](Proofs/BoundaryMachine.lean) | `CPU.executed` |
| [BoundaryTools](Proofs/BoundaryTools.lean) | `mesh_iff_cycles`, `mesh_of_even_bipartite`, `kernel_tets` |
| [CachedTimes](Proofs/CachedTimes.lean) | `RatGeom.fastAim_eq`, `RatGeom.fastInside_eq` |
| [CellIncidences](Proofs/CellIncidences.lean) | `Incidences.capacity`, `Incidences.gap` |
| [ChooseNormals](Proofs/ChooseNormals.lean) | `PanelTest.orient`, `normal_list` |
| [ClearSegment](Proofs/ClearSegment.lean) | `Unbent.chord` |
| [ClearViews](Proofs/ClearViews.lean) | `Unbent.locate`, `Unbent.kernel_of_clear` |
| [CliqueContacts](Proofs/CliqueContacts.lean) | `Incidences.four_cells` |
| [ClosedBodyUnique](Proofs/ClosedBodyUnique.lean) | `PL.Winding.equal_regions` |
| [CoherentMesh](Spec/CoherentMesh.lean) | `Lift.Coherent.lower` |
| [CoherentShell](Proofs/CoherentShell.lean) | `Lift.Coherent.listed`, `Lift.Coherent.solid` |
| [CoherentSlab](Proofs/CoherentSlab.lean) | `Lift.Coherent.free_poly` |
| [CoherentWalls](Proofs/CoherentWalls.lean) | `Lift.Coherent.wall_proper`, `Lift.Coherent.wall_cube` |
| [CommonExchange](Proofs/CommonExchange.lean) | `LocalScheme.common_exchange` |
| [CompactCone](Proofs/CompactCone.lean) | `PL.Neighborhood.charts_kernel` |
| [CompactCycles](Proofs/CompactCycles.lean) | `PL.compact_exact` |
| [CompactQuality](Proofs/CompactQuality.lean) | `SJ.Shapes.bound` |
| [CompatibleSize](Proofs/CompatibleSize.lean) | `edge_count`, `convex_reflex_count`, `compatible_kernel_size` |
| [CompleteContacts](Proofs/CompleteContacts.lean) | `Incidences.complete_of_tight` |
| [ConeContinuity](Proofs/ConeContinuity.lean) | `PL.Neighborhood.radial_cont` |
| [ConvexOffCorners](Proofs/ConvexOffCorners.lean) | `Unbent.finite_bad` |
| [CornerCharts](Proofs/CornerCharts.lean) | `PL.Neighborhood.off_corners`, `PL.Neighborhood.domain_iff_corners`, `PL.Neighborhood.embedded_corners` |
| [CornerCones](Proofs/CornerCones.lean) | `PL.Neighborhood.many_planes`, `PL.Neighborhood.CornerCone.kernel`, `PL.Neighborhood.domain_of_cones` |
| [CornerFan](Proofs/CornerFan.lean) | `PL.Neighborhood.ListedPoint.local_view`, `corner_fan_bounds`, `PL.Sphere.corner_fan`, `PL.sphere_cubification_fan` |
| [CornerNeighbors](Proofs/CornerNeighbors.lean) | `PL.Neighborhood.ListedPoint.corner`, `PL.Neighborhood.adjacent_finite`, `PL.Neighborhood.neighbors_half` |
| [CornerSeparation](Proofs/CornerSeparation.lean) | `SJ.Sign.cut_star`, `SJ.Sign.rigid` |
| [CountDirection](Proofs/CountDirection.lean) | `CPU.aim_value` |
| [CountElimination](Proofs/CountElimination.lean) | `CPU.eliminated`, `CPU.verify_ok`, `CPU.checked_spec` |
| [CountInside](Proofs/CountInside.lean) | `CPU.crossing_spec`, `CPU.in_cost` |
| [CountMatrix](Proofs/CountMatrix.lean) | `CPU.Dense.system_value`, `CPU.Dense.system_cost` |
| [CountSamples](Proofs/CountSamples.lean) | `CPU.samples_spec`, `CPU.gate_cost` |
| [CountVertices](Proofs/CountVertices.lean) | `CPU.generated` |
| [CubeInput](Proofs/CubeInput.lean) | `UnitTest.legal`, `UnitTest.cube_accepted` |
| [CubicBounds](Proofs/CubicBounds.lean) | `cubic_compatible`, `cubic_tets`, `cubic_hex` |
| [CutCode](Proofs/CutCode.lean) | `OrderedCut.distinguish`, `OrderedCut.count` |
| [CutCoordinates](Proofs/CutCoordinates.lean) | `OrderedCut.triangular_coeff` |
| [CutFace](Proofs/CutFace.lean) | `OrderedCut.wall` |
| [CutHeights](Proofs/CutHeights.lean) | `Lift.Across.cut_rise`, `Lift.Across.forest_coherent` |
| [CutInitial](Proofs/CutInitial.lean) | `OrderedCut.initial_bound` |
| [CutNested](Proofs/CutNested.lean) | `OrderedCut.overlap` |
| [DecideHex](Proofs/DecideHex.lean) | `TetTable.decide_given_tets` |
| [DetourFrames](Proofs/DetourFrames.lean) | `Pairing.frames` |
| [DualConnected](Proofs/DualConnected.lean) | `Pairing.cut_nonempty` |
| [DualCuts](Proofs/DualCuts.lean) | `Pairing.at_least_four` |
| [EdgeExceptions](Proofs/EdgeExceptions.lean) | `NormalList.regular` |
| [EdgeSlide](Proofs/EdgeSlide.lean) | `Unbent.slide` |
| [EdgeSubdivision](Proofs/EdgeSubdivision.lean) | `Subdivision.exists_route`, `Subdivision.paths`, `Subdivision.split_iff`, `Subdivision.mesh_iff_split`, `Subdivision.Table.encode`, `Subdivision.Table.decide_refined`, `Subdivision.available`, `Subdivision.correct_with` |
| [EdgeTransfer](Proofs/EdgeTransfer.lean) | `PL.EdgeProof.one_reflex_kernel` |
| [Elimination](Proofs/Elimination.lean) | `Elim.correct`, `Elim.feasible_iff` |
| [EmbeddedMesh](Proofs/EmbeddedMesh.lean) | `PL.Sphere.enclosed_mesh`, `PL.Sphere.enclosed_mesh_iff`, `PL.sphere_mesh_from_boundary`, `PL.embedded_example` |
| [EnclosureBall](Proofs/EnclosureBall.lean) | `PL.Sphere.ball_iff`, `PL.embedded_ball_iff` |
| [FaceMatching](Proofs/FaceMatching.lean) | `Pairing.sphere_criterion`, `sphere_pairs`, `strict_kernel_pairs` |
| [FacetImages](Proofs/FacetImages.lean) | `FacetChart.image_face` |
| [FacetSupports](Proofs/FacetSupports.lean) | `Lift.View.supporting` |
| [FacetSystem](Proofs/FacetSystem.lean) | `Lift.View.intersection` |
| [FacingIff](Proofs/FacingIff.lean) | `PL.Neighborhood.facing_of_kernel`, `PL.Neighborhood.facing_iff`, `PL.Neighborhood.domain_test`, `PL.Neighborhood.sphere_test` |
| [FacingKernel](Proofs/FacingKernel.lean) | `PL.Neighborhood.FacingPlanes.kernel` |
| [FacingPlanes](Spec/FacingPlanes.lean) | `PL.Neighborhood.CornerCone.facing` |
| [FanPlanes](Proofs/FanPlanes.lean) | `facing_of_global`, `fan_iff_planes`, `PL.Sphere.fan_iff`, `PL.Sphere.fan_ball` |
| [FanTest](Proofs/FanTest.lean) | `fan_kernel`, `tested_tets`, `tested_hex`, `fan_bound` |
| [FiniteCut](Proofs/FiniteCut.lean) | `PL.Puncturable.separator` |
| [FiniteExceptions](Proofs/FiniteExceptions.lean) | `Unbent.from_anchor`, `Unbent.convex_of_finite` |
| [FiveObstruction](Proofs/FiveObstruction.lean) | `Incidences.not_five`, `Incidences.strict_five`, `Incidences.bicuboid_gap`, `Incidences.warped_six`, `Incidences.sample_six` |
| [FlatBicuboid](Proofs/FlatBicuboid.lean) | `Lift.planar_bicuboid`, `Lift.planar_two_free_only`, `Lift.bicuboid_alternative` |
| [FlatTransport](Proofs/FlatTransport.lean) | `Unbent.drift` |
| [ForcedFacets](Proofs/ForcedFacets.lean) | `Lift.RegularLift.forces_facets`, `Lift.RegularLift.input`, `Lift.RegularLift.count` |
| [FourNormals](Proofs/FourNormals.lean) | `NormalList.visible`, `NormalList.has_kernel`, `room_four`, `NormalList.four`, `obstruction_four` |
| [FourPanels](Proofs/FourPanels.lean) | `Incidences.two_at` |
| [FreeMaximum](Proofs/FreeMaximum.lean) | `Lift.Rise.ascent`, `Lift.Rise.realize` |
| [FreeRows](Proofs/FreeRows.lean) | `Lift.Across.free_sparse` |
| [GateTest](Proofs/GateTest.lean) | `RatGeom.Names.accepts_iff` |
| [GenericHeights](Proofs/GenericHeights.lean) | `Lift.Zono.Data.choose_height`, `Lift.Zono.Data.unique_plane` |
| [GeometricToTopological](Proofs/GeometricToTopological.lean) | `geometric_to_topological`, `topological_iff_geometric` |
| [GlobalPigment](Proofs/GlobalPigment.lean) | `Pairing.Plan.residual_fill` |
| [HexCost](Proofs/HexCost.lean) | `Elim.counted_spec`, `Elim.certificate_length` |
| [HexGF2](Proofs/HexGF2.lean) | `encode_rational`, `hex_gf2_iff`, `mesh_iff_gf2`, `Represents.spec` |
| [HingeAscent](Proofs/HingeAscent.lean) | `Lift.FacetSystem.ascent`, `Lift.FacetSystem.maximum_mem`, `Lift.FacetSystem.global_system` |
| [HingeChecks](Proofs/HingeChecks.lean) | `Lift.Across.rows`, `Lift.Across.test_iff`, `Lift.Across.sparse` |
| [HingeCount](Proofs/HingeCount.lean) | `Lift.Across.bound` |
| [HingeLift](Proofs/HingeLift.lean) | `Lift.facet_iff_vertex`, `Lift.facet_iff_lift`, `Lift.warped_facets` |
| [HingeNeighbor](Proofs/HingeNeighbor.lean) | `Lift.Across.neighbor` |
| [HubBoundary](Proofs/HubBoundary.lean) | `Lift.Rise.common_value`, `Lift.Rise.panel_values` |
| [HubEdges](Proofs/HubEdges.lean) | `Lift.Across.match_right` |
| [HubHeights](Proofs/HubHeights.lean) | `Lift.Across.DoubleHub.forms`, `Lift.Across.HubForms.rise`, `Lift.Across.DoubleHub.coherent` |
| [HubTriangles](Proofs/HubTriangles.lean) | `Lift.Across.four_touch` |
| [IdentifyRegion](Proofs/IdentifyRegion.lean) | `surface_unique`, `Represents.unique_input` |
| [ImageFrontier](Proofs/ImageFrontier.lean) | `PL.LocalImage.from_injection`, `PL.LocalImage.injection_frontier` |
| [InteriorPL](Proofs/InteriorPL.lean) | `PL.LocalImage.into_interior` |
| [JacobianBound](Proofs/JacobianBound.lean) | `SJ.Bounds.scaled_bound`, `SJ.Bounds.complete`, `SJ.Bounds.Rational.test_iff`, `SJ.Bounds.Rational.sound`, `SJ.Bounds.Rational.exists_test` |
| [JacobianBoxes](Proofs/JacobianBoxes.lean) | `SJ.Bounds.column_edges` |
| [JoinedRings](Proofs/JoinedRings.lean) | `Pairing.Plan.conforming` |
| [LiftCellCount](Proofs/LiftCellCount.lean) | `Lift.negative_many`, `Lift.one_panel`, `Lift.many_cells`, `Lift.new_corner` |
| [LiftCertificate](Proofs/LiftCertificate.lean) | `Lift.vertex_iff`, `Lift.warped_system` |
| [LiftVertices](Proofs/LiftVertices.lean) | `Lift.from_vertices`, `Lift.strict_from_vertices`, `Lift.six_input`, `Lift.ordinary` |
| [LinearCleanup](Proofs/LinearCleanup.lean) | `Sweep.finish`, `Sweep.linear`, `Sweep.first` |
| [LinkExample](Proofs/LinkExample.lean) | `Links.ring_weights` |
| [LinkExchange](Proofs/LinkExchange.lean) | `Links.synchronized` |
| [LocalCharts](Proofs/LocalCharts.lean) | `PL.Neighborhood.local_chart` |
| [LocalWeights](Proofs/LocalWeights.lean) | `LocalScheme.certify` |
| [LooseBelt](Spec/LooseBelt.lean) | `Lift.Belt.Strip.propagate` |
| [MachinePolynomial](Proofs/MachinePolynomial.lean) | `CPU.timing` |
| [MeshClique](Proofs/MeshClique.lean) | `Lift.Across.clique_bound` |
| [MissingNeighbors](Proofs/MissingNeighbors.lean) | `Lift.Across.missing_bound` |
| [NormalConsequences](Proofs/NormalConsequences.lean) | `NormalList.rays`, `four_side_bound`, `PL.Sphere.has_normals`, `PL.Sphere.four`, `PL.sphere_cubification_four` |
| [NormalizedFan](Proofs/NormalizedFan.lean) | `Pairing.normalized_fan` |
| [OneReflex](Proofs/OneReflex.lean) | `one_reflex_kernel`, `one_reflex_tets`, `one_reflex_hex` |
| [OpenEdgeViews](Proofs/OpenEdgeViews.lean) | `Unbent.unblocked` |
| [OpenSide](Proofs/OpenSide.lean) | `PL.Neighborhood.connected_side` |
| [OutsidePatch](Proofs/OutsidePatch.lean) | `PL.LocalImage.squeeze` |
| [PairedPanels](Proofs/PairedPanels.lean) | `Lift.Across.six_slots`, `Lift.Across.two_exterior` |
| [PairPatches](Proofs/PairPatches.lean) | `Pairing.Plan.charts`, `Pairing.Plan.expense` |
| [PairSchedule](Proofs/PairSchedule.lean) | `Pairing.schedule` |
| [PanelExtension](Proofs/PanelExtension.lean) | `NormalAtPanel.extend`, `NormalAtPanel.necessary` |
| [PanelPatch](Proofs/PanelPatch.lean) | `PanelTest.center`, `PanelTest.within` |
| [PatchCriterion](Proofs/PatchCriterion.lean) | `Sampling.criterion` |
| [PatchFamily](Proofs/PatchFamily.lean) | `LocalScheme.fill_total` |
| [PerfectPairing](Proofs/PerfectPairing.lean) | `Pairing.of_criterion` |
| [PhysicalAssignments](Proofs/PhysicalAssignments.lean) | `LocalScheme.transport` |
| [PlanarJacobian](Proofs/PlanarJacobian.lean) | `SJ.Sign.directed`, `SJ.Sign.nonsingular`, `planar_hex_positive`, `mesh_positive`, `regular_instance_bound` |
| [PlaneMatrix](Proofs/PlaneMatrix.lean) | `PL.Neighborhood.matrix_kernel` |
| [PlaneProjection](Proofs/PlaneProjection.lean) | `Lift.View.Plane.preserves` |
| [PLBall](Proofs/PLBall.lean) | `PL.from_extension`, `PL.cube_sphere`, `PL.reduce_schoenflies`, `PL.Star.ambient`, `PL.Star.extension`, `PL.Star.cubification`, `PL.Star.example_skin` |
| [ProjectedCells](Proofs/ProjectedCells.lean) | `Lift.View.Sight.cube` |
| [ProjectedCenters](Proofs/ProjectedCenters.lean) | `SJ.Volume.controlled_children` |
| [ProjectedSkin](Proofs/ProjectedSkin.lean) | `Lift.View.Sight.prescribed` |
| [PunctureCriterion](Proofs/PunctureCriterion.lean) | `PL.puncturable_iff`, `PL.puncturable_of_domain` |
| [PuncturedSolid](Proofs/PuncturedSolid.lean) | `PL.Winding.pass_to_solid` |
| [QuadCross](Proofs/QuadCross.lean) | `PL.Neighborhood.cross_ray`, `PL.Neighborhood.no_cross` |
| [QuadDegree](Proofs/QuadDegree.lean) | `PL.Neighborhood.link_degree` |
| [QuadDiagonal](Proofs/QuadDiagonal.lean) | `PL.Neighborhood.RingAt.diagonal`, `PL.Neighborhood.RingAt.choose` |
| [QuadFacing](Proofs/QuadFacing.lean) | `PL.Neighborhood.tune`, `PL.Neighborhood.Across.pick`, `PL.Neighborhood.RingAt.facing` |
| [QuadFrame](Proofs/QuadFrame.lean) | `PL.Neighborhood.Across`, `PL.Neighborhood.Frame`, `PL.Neighborhood.Frame.resolve` |
| [QuadLinks](Proofs/QuadLinks.lean) | `PL.Neighborhood.Spoke`, `PL.Neighborhood.Linked`, `PL.Neighborhood.Linked.swap`, `PL.Neighborhood.spokes_unique` |
| [QuadOpposite](Proofs/QuadOpposite.lean) | `PL.Neighborhood.RingAt`, `PL.Neighborhood.link_pair` |
| [QuadPanel](Proofs/QuadPanel.lean) | `PL.Neighborhood.panel_side` |
| [QuadRing](Proofs/QuadRing.lean) | `PL.Neighborhood.ring_at`, `PL.Neighborhood.RingAt.sides` |
| [QualityAngle](Proofs/QualityAngle.lean) | `SJ.affine_line`, `SJ.bad_angle` |
| [QualityCharts](Proofs/QualityCharts.lean) | `Pairing.Initial.charts` |
| [QualityObstruction](Proofs/QualityObstruction.lean) | `no_uniform_sj`, `no_quality_constant` |
| [QualityPlan](Proofs/QualityPlan.lean) | `Pairing.Initial.plans` |
| [QuickHex](Proofs/QuickHex.lean) | `quick_correct`, `quick_agrees`, `quick_cube` |
| [QuickMachine](Proofs/QuickMachine.lean) | `CPU.quickMachine_value`, `CPU.quickExecute_value`, `CPU.support_path`, `CPU.quickExecute_cost`, `CPU.quick_capacity`, `CPU.quickBitRun_value`, `CPU.quickBitRun_correct`, `CPU.quickBitRun_polytime`, `CPU.quickBitRun_cube` |
| [RayCriterion](Proofs/RayCriterion.lean) | `Unbent.grid_rays`, `Unbent.reflex_open`, `Unbent.reached`, `Unbent.visible_outside`, `reflex_rays_iff`, `kernel_iff_reflex_rays` |
| [RayExample](Proofs/RayExample.lean) | `Bend.determined`, `Bend.ray_example` |
| [RayMembership](Proofs/RayMembership.lean) | `RatGeom.Names.inside_iff` |
| [RaySphere](Proofs/RaySphere.lean) | `PL.Sphere.ray_test`, `PL.Sphere.ray_kernel`, `PL.Sphere.ray_ball`, `PL.sphere_cubification_rays` |
| [RayTransfer](Proofs/RayTransfer.lean) | `PL.EdgeProof.reflex_rays_iff`, `PL.EdgeProof.fan_kernel` |
| [ReducedConsequences](Proofs/ReducedConsequences.lean) | `cube40_reduced`, `convex40_reduced`, `kernel_reflex_reduced`, `kernel_joint_instance`, `regular_instance_reduced` |
| [ReferenceCenters](Proofs/ReferenceCenters.lean) | `SJ.Volume.centers` |
| [RefinedBounds](Proofs/RefinedBounds.lean) | `cleanup_tets`, `cleanup_mesh`, `reflex_refinement_iff`, `reflex_hex_of_refinement` |
| [RefinedPA](Proofs/RefinedPA.lean) | `LocalScheme.instancePA` |
| [RefinedTA](Proofs/RefinedTA.lean) | `LocalScheme.instanceTA` |
| [RefinedTB](Proofs/RefinedTB.lean) | `LocalScheme.instanceTB` |
| [ReflexHex](Proofs/ReflexHex.lean) | `kernel_reflex_bound`, `reflex_hex_of_tets`, `sphere_reflex_of_tets`, `locally_convex_not_reflex`, `Aperture.flat_seam`, `Aperture.reentrant_section`, `Aperture.reflex_iff_angle` |
| [RegionFilling](Proofs/RegionFilling.lean) | `PL.necessary`, `PL.Puncturable.from_color`, `PL.Puncturable.bounded`, `PL.Puncturable.mesh_iff` |
| [RegisterSizes](Proofs/RegisterSizes.lean) | `RatGeom.Register.sizes`, `RatGeom.Register.comparison` |
| [RegularFamily](Proofs/RegularFamily.lean) | `regular_normal_forms`, `regular_count_quality`, `regular_family_quality` |
| [RegularQuality](Proofs/RegularQuality.lean) | `SJ.regular_nonempty`, `SJ.regular_size` |
| [ReversePatch](Proofs/ReversePatch.lean) | `Unbent.beyond_iff`, `Unbent.beyond_open`, `Unbent.exclude_by_exit` |
| [ReversePiece](Proofs/ReversePiece.lean) | `PL.LocalImage.reverse_pieces` |
| [ReverseView](Proofs/ReverseView.lean) | `PL.Neighborhood.opposite` |
| [RouteTransfer](Proofs/RouteTransfer.lean) | `PL.WeakProof.cubic_compatible`, `PL.WeakProof.construct_joint`, `PL.Puncturable.compare`, `PL.Puncturable.construct` |
| [SampleCover](Proofs/SampleCover.lean) | `Sampling.sampled` |
| [SampleIndex](Proofs/SampleIndex.lean) | `RatGeom.size_bound`, `RatGeom.Names.sampled` |
| [SampleMean](Proofs/SampleMean.lean) | `Sampling.finite_test` |
| [ScalePatch](Proofs/ScalePatch.lean) | `Unbent.dilate`, `Unbent.outside_prefix` |
| [ScalePlanes](Proofs/ScalePlanes.lean) | `Lift.Across.quad_scale` |
| [SchlegelEquivalence](Proofs/SchlegelEquivalence.lean) | `Lift.from_almost`, `Lift.schlegel_iff`, `Lift.three_of_four`, `Lift.targets_iff` |
| [SchlegelProjection](Proofs/SchlegelProjection.lean) | `Lift.View.Sight.mesh`, `Lift.View.Sight.certificate` |
| [SeamRigidity](Proofs/SeamRigidity.lean) | `Lift.Belt.Strip.off_end`, `Lift.seam_rigid`, `Lift.warped_coherent_input` |
| [SegmentSum](Spec/SegmentSum.lean) | `Lift.Zono.SumData`, `Lift.Zono.SumData.solid`, `Lift.Zono.SumData.reduced`, `Lift.Zono.IsSegmentSum` |
| [SeparatePatches](Proofs/SeparatePatches.lean) | `Pairing.Plan.separate` |
| [SeparateSides](Proofs/SeparateSides.lean) | `PL.Neighborhood.both_sides`, `PL.Neighborhood.separates` |
| [SevenGeneral](Proofs/SevenGeneral.lean) | `warped_seven_general`, `small_iff_planar` |
| [SevenLower](Proofs/SevenLower.lean) | `six_coherent`, `warped_seven`, `warped_range`, `warped_sample_lower` |
| [ShadowBalance](Proofs/ShadowBalance.lean) | `PL.Winding.sides_cancel` |
| [ShadowGeneric](Proofs/ShadowGeneric.lean) | `PL.Winding.generic_point` |
| [ShadowReturn](Proofs/ShadowReturn.lean) | `PL.Winding.Planes.exact_skin` |
| [ShadowSum](Proofs/ShadowSum.lean) | `PL.Winding.Planes.jump` |
| [ShadowWalls](Proofs/ShadowWalls.lean) | `PL.Winding.planes` |
| [SharedPlane](Proofs/SharedPlane.lean) | `Lift.Across.plane` |
| [SharedTriangle](Proofs/SharedTriangle.lean) | `Pairing.plan` |
| [SixNeighbors](Proofs/SixNeighbors.lean) | `Lift.Across.double_of_dense`, `Lift.Across.six_hubs` |
| [SixRows](Proofs/SixRows.lean) | `Lift.Across.six_conflict`, `Lift.Across.six_no_row` |
| [SphereChart](Proofs/SphereChart.lean) | `Radial.kernel_sphere` |
| [SphereCubification](Proofs/SphereCubification.lean) | `convex40_uniform`, `cube40_uniform`, `sphere_surface_fill`, `kernel_even_bound`, `sphere_surface_cycles`, `cube40_example` |
| [SphereCycles](Proofs/SphereCycles.lean) | `sphere_face_span`, `sphere_cycles` |
| [SphereEnclosure](Proofs/SphereEnclosure.lean) | `PL.Sphere.enclosure`, `PL.Sphere.enclosed_eq`, `PL.Sphere.puncturable`, `PL.Sphere.manifold_iff` |
| [SpherePunctures](Proofs/SpherePunctures.lean) | `Pairing.punctured` |
| [SplitViews](Proofs/SplitViews.lean) | `PL.Neighborhood.split_views` |
| [StraightFaces](Proofs/StraightFaces.lean) | `Lift.View.Straight.iso` |
| [StrictKernelReduced](Proofs/StrictKernelReduced.lean) | `strict_kernel_count`, `strict_kernel_reduced_bound`, `strict_kernel_target`, `bicuboid_reduced_bound`, `cube40_reduced_bound` |
| [SubdividedCube](Proofs/SubdividedCube.lean) | `convex_size_of_cycles`, `convex_bound_if_feasible`, `cube_not_unbounded`, `cube40_of_reduction` |
| [SupportTest](Proofs/SupportTest.lean) | `RatGeom.Names.convex` |
| [SurveyMachine](Proofs/SurveyMachine.lean) | `CPU.scanAll_ok`, `CPU.scanAll_ticks`, `CPU.survey_value`, `CPU.survey_cost`, `CPU.survey_registers` |
| [SweepBudget](Proofs/SweepBudget.lean) | `Sweep.planar_budget` |
| [SweepChoice](Proofs/SweepChoice.lean) | `Sweep.few_mates` |
| [SweepDrop](Proofs/SweepDrop.lean) | `Sweep.remove_one`, `Sweep.step` |
| [SweepHeight](Proofs/SweepHeight.lean) | `Sweep.height`, `Sweep.coordinates` |
| [SweepShell](Proofs/SweepShell.lean) | `Sweep.shell_cost` |
| [SweepThird](Proofs/SweepThird.lean) | `Sweep.third` |
| [SwitchBounds](Proofs/SwitchBounds.lean) | `compatible_switch`, `change_diagonals`, `prescribed_iff` |
| [SwitchMeet](Proofs/SwitchMeet.lean) | `Switch.contact` |
| [SwitchRebuild](Proofs/SwitchRebuild.lean) | `Switch.rebuild` |
| [SwitchSides](Proofs/SwitchSides.lean) | `Switch.shared` |
| [TableCycle](Proofs/TableCycle.lean) | `Links.with_pa` |
| [TetEncoding](Proofs/TetEncoding.lean) | `table_exists`, `table_test_cube`, `checkRadial_iff`, `coded_cube` |
| [ThreeSides](Proofs/ThreeSides.lean) | `PL.Neighborhood.orient_faces` |
| [TilePAFill](Proofs/TilePAFill.lean) | `PolyHex.TileCert.PA.indexed`, `PolyHex.TileCert.PA.valid`, `PolyHex.TileCert.PA.aligned`, `PolyHex.TileCert.PA.geometric_skin`, `PolyHex.TileCert.PA.rational` |
| [TileTAFill](Proofs/TileTAFill.lean) | `PolyHex.TileCert.TA.indexed`, `PolyHex.TileCert.TA.valid`, `PolyHex.TileCert.TA.aligned`, `PolyHex.TileCert.TA.geometric_skin`, `PolyHex.TileCert.TA.rational` |
| [TileTBFill](Proofs/TileTBFill.lean) | `PolyHex.TileCert.TB.indexed`, `PolyHex.TileCert.TB.valid`, `PolyHex.TileCert.TB.aligned`, `PolyHex.TileCert.TB.geometric_skin`, `PolyHex.TileCert.TB.rational` |
| [TopologicalEquivalence](Proofs/TopologicalEquivalence.lean) | `topological_to_cycles`, `topological_to_geometric`, `no_topological_counterexample` |
| [TOPP27](https://github.com/lililii124/PolyHex-/blob/c07c27daaeaea42295f0750513aee43f4dd8599e/supplements/topp27/lean/TOPP27.lean) | `alternates_of_simply_connected`, `all_boundary_cycles_even`, `boundary_parity_of_simply_connected`, `cycles_iff_even_of_simply_connected`, `topp27`, `topp27_sufficiency`, `topp27_simultaneous` |
| [TOPP27Geometry](https://github.com/lililii124/PolyHex-/blob/c07c27daaeaea42295f0750513aee43f4dd8599e/supplements/topp27/lean/TOPP27Geometry.lean) | `topp27_explicit_geometry` |
| [TravelTimes](Proofs/TravelTimes.lean) | `RatGeom.skin_at`, `RatGeom.count_at`, `RatGeom.cachedInside_eq` |
| [TreeLift](Proofs/TreeLift.lean) | `Lift.Across.solve_cuts`, `Lift.Across.solve_forest`, `Lift.Across.solve_two`, `Lift.Across.free_solution` |
| [Trivalent](Proofs/Trivalent.lean) | `PL.Neighborhood.TrivalentAt.cone`, `PL.Neighborhood.trivalent_chart`, `PL.Neighborhood.check_high_valence`, `PL.Neighborhood.embedded_high_valence` |
| [TwoViews](Proofs/TwoViews.lean) | `PL.Neighborhood.two_views` |
| [UniformAssembly](Proofs/UniformAssembly.lean) | `Pairing.Plan.uniform_on_frames` |
| [ValenceFour](Proofs/ValenceFour.lean) | `PL.Neighborhood.four_facing`, `PL.Neighborhood.four_chart`, `PL.Neighborhood.domain_five`, `PL.Neighborhood.sphere_five`, `PL.Neighborhood.four_domain`, `four_fan_bounds`, `PL.sphere_cubification_four_fan` |
| [VertexAgreement](Proofs/VertexAgreement.lean) | `Lift.Across.incident_chain` |
| [VertexChart](Proofs/VertexChart.lean) | `Lift.Across.chart_away` |
| [VertexList](Proofs/VertexList.lean) | `RatGeom.candidate_count` |
| [Viewpoint](Proofs/Viewpoint.lean) | `Lift.View.Diagram.eye` |
| [WarpedExample](Proofs/WarpedExample.lean) | `Warp.rational_warped_input`, `Warp.example_mesh` |
| [WarpedLower](Proofs/WarpedLower.lean) | `Incidences.ring_two`, `Incidences.small_shared`, `Incidences.warped_lower` |
| [WarpedNecessary](Proofs/WarpedNecessary.lean) | `Lift.many_sides`, `Lift.warped_count`, `Lift.warped_sides`, `Lift.no_lift_without_inner_corner` |
| [WarpRigidity](Proofs/WarpRigidity.lean) | `Lift.warped_boundary_rigid`, `Lift.warped_same_mesh`, `Lift.warped_free_iff`, `Lift.warped_free_checks`, `Lift.warped_free_lower`, `Lift.warped_sample_free` |
| [WeightsPA](Proofs/WeightsPA.lean) | `LocalScheme.solvePA` |
| [WeightsTA](Proofs/WeightsTA.lean) | `LocalScheme.solveTA` |
| [WeightsTB](Proofs/WeightsTB.lean) | `LocalScheme.solveTB` |
| [ZeroGraph](Proofs/ZeroGraph.lean) | `Links.omit_one` |
| [ZeroReflex](Proofs/ZeroReflex.lean) | `reflex_zero_iff_convex`, `zero_reflex_tets`, `zero_reflex_hex` |
| [ZonoAxes](Proofs/ZonoAxes.lean) | `Lift.Zono.SumData.ready` |
| [ZonoCodes](Proofs/ZonoCodes.lean) | `Lift.Zono.SumData.codes` |
| [ZonoCount](Proofs/ZonoCount.lean) | `Lift.Zono.Data.permute`, `Lift.Zono.Data.cell_count` |
| [ZonoEstimate](Proofs/ZonoEstimate.lean) | `Lift.Zono.sqrt_bound`, `Lift.Zono.panel_bound` |
| [ZonoGeneral](Proofs/ZonoGeneral.lean) | `Lift.Zono.SumData.pattern`, `Lift.Zono.SumData.general` |
| [ZonoMerge](Proofs/ZonoMerge.lean) | `Lift.Zono.SumData.merge_solid` |
| [ZonoMesh](Proofs/ZonoMesh.lean) | `Lift.Zono.Data.meet`, `Lift.Zono.Data.belongs`, `Lift.Zono.Data.mesh` |
| [ZonoNormalize](Proofs/ZonoNormalize.lean) | `Lift.Zono.SumData.fewer`, `Lift.Zono.SumData.normalize` |
| [ZonoOptimum](Proofs/ZonoOptimum.lean) | `Lift.Zono.Data.nonascent`, `Lift.Zono.Data.best_mem` |
| [ZonoPairForm](Proofs/ZonoPairForm.lean) | `Lift.Zono.Data.pair_form` |
| [ZonoPairs](Proofs/ZonoPairs.lean) | `Lift.Zono.Data.zeros`, `Lift.Zono.Data.common_zero`, `Lift.Zono.Data.panel_peak` |
| [ZonoPanelBound](Proofs/ZonoPanelBound.lean) | `Lift.Zono.Data.panels` |
| [ZonoParameters](Proofs/ZonoParameters.lean) | `Lift.Zono.Data.region_witness` |
| [ZonoPrism](Proofs/ZonoPrism.lean) | `Lift.Zono.face_transport`, `Lift.Zono.prism` |
| [ZonoRegular](Proofs/ZonoRegular.lean) | `Lift.Zono.Data.coherent`, `Lift.Zono.Data.solve` |
| [ZonoResult](Proofs/ZonoResult.lean) | `Lift.Zono.segment_sum` |
| [ZonoSlope](Proofs/ZonoSlope.lean) | `Lift.Zono.Data.level_le` |
| [ZonoSupports](Proofs/ZonoSupports.lean) | `Lift.Zono.in_panel`, `Lift.Zono.four_points` |
| [Zonotope](Spec/Zonotope.lean) | `Lift.Zono.bounds`, `Lift.Zono.Data`, `Lift.Zono.Data.solid`, `Lift.Zono.Data.point`, `Lift.Zono.Data.plane`, `Lift.Zono.Data.generic`, `Lift.Zono.Data.level`, `Lift.Zono.Data.region` |
| [ZonoUnique](Proofs/ZonoUnique.lean) | `Lift.Zono.Data.boundary_unique`, `Lift.Zono.Data.frontier_extreme` |
| [ZonoUnit](Proofs/ZonoUnit.lean) | `Lift.Zono.unit` |
| [ZonoVariation](Proofs/ZonoVariation.lean) | `Lift.Zono.Data.first_variation` |
