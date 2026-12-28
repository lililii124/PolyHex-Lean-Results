# 分项证明索引

D 表示 `Domain K`，S 表示 `Surface K B`。表中状态针对各行列出的命题。带条件的上界需要额外前提。点击定理名可打开源文件，公理栏链接到对应检查记录。

|编号|命题|状态|Lean 入口|前提与范围|检查|
|---|---|---|---|---|---|
|P02.1|公用判据|已闭合|[`mesh_iff_cycles`](Proofs/BoundaryTools.lean)|D、S，严格保边界|[公理](audit/entries.tsv#L2)|
|P02.2|二染色充分性|已闭合|[`mesh_of_even_bipartite`](Proofs/BoundaryTools.lean)|D、S、偶面、全体原边异色|[公理](audit/entries.tsv#L3)|
|P02.3|双立方体恰十面|已闭合|[`bicuboid_card`](Proofs/Bicuboid.lean)|三层单射与独立转向的面表|[公理](audit/entries.tsv#L5)|
|P02.4|环末边在内的真实边二染色|已闭合|[`bicuboid_coloring`](Proofs/Bicuboid.lean)|Bicuboid|[公理](audit/entries.tsv#L6)|
|P02.5|任意合法双立方体能填|已闭合|[`bicuboid_fill`](Proofs/Bicuboid.lean)|D、S、Bicuboid，不要求凸或腰面|[公理](audit/entries.tsv#L7)|
|P02.6|凸扭腰双立方体能填|已闭合|[`warped_bicuboid_exists`](Proofs/Bicuboid.lean)|D、S、凸、腰部四点仿射独立|[公理](audit/entries.tsv#L8)|
|P02.7|有理扭腰输入非空|已闭合|[`Warp.rational_warped_input`](Proofs/WarpedExample.lean)|无外加数据，十二个整点|[公理](audit/entries.tsv#L9)|
|P02.8|同一见证的粗界和有理性|已闭合|[`bicuboid_convex_bound`](Proofs/Bicuboid.lean)|D、S、凸、Bicuboid，T = 20，H ≤ 7,711,360|[公理](audit/entries.tsv#L11)|
|P02.10|双立方体 H ≤ 161,080|条件结果|[`bicuboid_bound_of_reduction`](Proofs/Bicuboid.lean)|还须 StrictKernelTarget|[公理](audit/entries.tsv#L12)|
|P03.1|凸体 H ≤ 771,136 F|已闭合|[`convex_size_of_cycles`](Proofs/SubdividedCube.lean)|D、S、凸、Cycles|[公理](audit/entries.tsv#L13)|
|P03.2|已能填的凸体有同一粗界|已闭合|[`convex_bound_if_feasible`](Proofs/SubdividedCube.lean)|D、S、凸、可填|[公理](audit/entries.tsv#L14)|
|P03.3|显式否定最少数量无界|已闭合|[`cube_not_unbounded`](Proofs/SubdividedCube.lean)|否定 ∀N ∃B 的原式，含可填性|[公理](audit/entries.tsv#L17)|
|P03.4|严格核点与偶面足够|已闭合|[`kernel_even_bound`](Proofs/SphereCubification.lean)|D、S、HasKernel、偶面，含同一网格有理性|[公理](audit/entries.tsv#L56)|
|P03.5|所有标准立方体细分|已闭合|[`cube40_uniform`](Proofs/SphereCubification.lean)|只需 S、偶面、F ≤ 40，H ≤ 30,845,440|[公理](audit/entries.tsv#L16)|
|P03.6|任意位置尺度和朝向|已闭合|[`convex40_uniform`](Proofs/SphereCubification.lean)|所有 D、S 凸体，偶面且 F ≤ 40|[公理](audit/entries.tsv#L15)|
|P03.7|改进至 644,320|条件结果|[`cube40_of_reduction`](Proofs/SubdividedCube.lean)|还须 StrictKernelTarget|[公理](audit/entries.tsv#L18)|
|P04.1|几何单元逐面参数化|已闭合|[`FacetChart.image_face`](Proofs/FacetImages.lean)|凸立方体面格，全部子面|[公理](audit/entries.tsv#L19)|
|P04.2|几何推出拓扑|已闭合|[`geometric_to_topological`](Proofs/GeometricToTopological.lean)|S、几何可填|[公理](audit/entries.tsv#L21)|
|P04.3|曲面单元推出两项奇偶条件|已闭合|[`topological_to_cycles`](Proofs/TopologicalEquivalence.lean)|D、TopologicalFill|[公理](audit/entries.tsv#L20)|
|P04.4|拓扑推出几何|已闭合|[`topological_to_geometric`](Proofs/TopologicalEquivalence.lean)|D、S、拓扑可填|[公理](audit/entries.tsv#L22)|
|P04.5|同一实体同一边界的等价性|已闭合|[`topological_iff_geometric`](Proofs/GeometricToTopological.lean)|D、S，内部连接可以改变|[公理](audit/entries.tsv#L23)|
|P04.6|排除拓扑可填而几何不可填|已闭合|[`no_topological_counterexample`](Proofs/TopologicalEquivalence.lean)|PolyHex 输入模型|[公理](audit/entries.tsv#L24)|
|P05.1|原始无向边计数|已闭合|[`edge_count`](Proofs/CompatibleSize.lean)|S，分段边数 = 2F|[公理](audit/entries.tsv#L25)|
|P05.2|小横截面和大于半周的开扇区|已闭合|[`Aperture.reflex_iff_angle`](Proofs/ReflexHex.lean)|D、S、原始边，反向射线判据，未构造数值弧度函数|[公理](audit/entries.tsv#L90)|
|P05.3|共面缝不计数|已闭合|[`Aperture.flat_seam`](Proofs/ReflexHex.lean)|D、S、原始边，中点处各面在同一平面|[公理](audit/entries.tsv#L88)|
|P05.4|270° 横截面测试|仅特例|[`Aperture.reentrant_section`](Proofs/ReflexHex.lean)|局部模型，无全局紧致性|[公理](audit/entries.tsv#L89)|
|P05.5|凸体无凹棱|已闭合|[`convex_reflex_count`](Proofs/CompatibleSize.lean)|凸，任意 B|[公理](audit/entries.tsv#L26)|
|P05.6|任意对角线的四面体界|仅特例|[`kernel_tets`](Proofs/BoundaryTools.lean)|D、S、有严格核点，T = 2F|[公理](audit/entries.tsv#L4)|
|P05.7|六面体双参数界|仅特例|[`kernel_reflex_bound`](Proofs/ReflexHex.lean)|D、S、有严格核点、偶面|[公理](audit/entries.tsv#L28)|
|P05.9|一般六面体界|条件结果|[`reflex_hex_of_tets`](Proofs/ReflexHex.lean)|还须 ReflexTetTarget，得到 b = 385568a|[公理](audit/entries.tsv#L29)|
|P05.10|球面偶面消去 Cycles|条件结果|[`sphere_reflex_of_tets`](Proofs/ReflexHex.lean)|还须 ReflexTetTarget|[公理](audit/entries.tsv#L59)|
|P06.1|球面闭边标记和面边界生成|已闭合|[`sphere_face_span`](Proofs/SphereCycles.lean)|D、Grid、边界同胚到范数球面|[公理](audit/entries.tsv#L30)|
|P06.2|任意偶度原边集的面分解|已闭合|[`sphere_cycles`](Proofs/SphereCycles.lean)|同上、Lists、原边子集、各顶点偶度|[公理](audit/entries.tsv#L31)|
|P06.3|给定实体的球面填充|已闭合|[`sphere_surface_fill`](Proofs/SphereCubification.lean)|D、S、边界球面同胚、偶面|[公理](audit/entries.tsv#L32)|
|P06.4|严格核点给出球面同胚|已闭合|[`Radial.kernel_sphere`](Proofs/SphereChart.lean)|D、HasKernel|[公理](audit/entries.tsv#L33)|
|P06.5|三维 PL 输入与三球构造|条件结果|[`PL.from_extension`](Proofs/PLBall.lean)|还须相应环境同胚与双向有限仿射性|[公理](audit/entries.tsv#L34)|
|P06.6|嵌入球面 PL 延拓路线|条件结果|[`PL.reduce_schoenflies`](Proofs/PLBall.lean)|还须 PL.SchoenfliesTarget|[公理](audit/entries.tsv#L58)|
|P06.7|标准立方体球面非空实例|仅特例|[`PL.cube_sphere`](Proofs/PLBall.lean)|六面|[公理](audit/entries.tsv#L35)|
|P06.7a|径向嵌入的全空间延拓|仅特例|[`PL.Star.ambient`](Proofs/PLBall.lean)|两端均满足每条射线恰交一次，给定边界 PLIso|[公理](audit/entries.tsv#L94)|
|P06.7b|只给径向 PL 球面|仅特例|[`PL.Star.cubification`](Proofs/PLBall.lean)|仅需 PL.Sphere、存在上述中心、偶面|[公理](audit/entries.tsv#L96)|
|P06.7c|径向 PL 输入非空|仅特例|[`PL.Star.example_skin`](Proofs/PLBall.lean)|六面|[公理](audit/entries.tsv#L97)|
|P07.1|全空间多线性沿坐标导数|已闭合|[`SJ.affine_line`](Proofs/QualityAngle.lean)|任意八点，任意实坐标，精确增量公式|[公理](audit/entries.tsv#L36)|
|P07.2|单元全域有效性|已闭合|[`planar_hex_positive`](Proofs/PlanarJacobian.lean)|HexCell 和单角正定向，含端点|[公理](audit/entries.tsv#L65)|
|P07.3|所有单元同时有正下界|已闭合|[`mesh_positive`](Proofs/PlanarJacobian.lean)|固定 Mesh 后选正数，逐单元定向|[公理](audit/entries.tsv#L66)|
|P07.4|导向量凸组合|已闭合|[`SJ.Bounds.column_edges`](Proofs/JacobianBoxes.lean)|闭参考立方体|[公理](audit/entries.tsv#L67)|
|P07.5|混合行列式证书的下界|已闭合|[`SJ.Bounds.scaled_bound`](Proofs/JacobianBound.lean)|Pass、EdgeBound 与两正数，得到 m/(2M)³|[公理](audit/entries.tsv#L68)|
|P07.6|有限证书存在|已闭合|[`SJ.Bounds.complete`](Proofs/JacobianBound.lean)|每个正向 HexCell|[公理](audit/entries.tsv#L69)|
|P07.7|有理证书可执行核验|已闭合|[`SJ.Bounds.Rational.sound`](Proofs/JacobianBound.lean)|固定有理坐标，test 返回真|[公理](audit/entries.tsv#L92)|
|P07.8|有理证书完备性|已闭合|[`SJ.Bounds.Rational.exists_test`](Proofs/JacobianBound.lean)|有理角点和正定向|[公理](audit/entries.tsv#L93)|
|P07.9|所有可填六面凸输入上的统一质量|有已验证反例|[`no_uniform_sj`](Proofs/QualityObstruction.lean)|每个 ε > 0 同时排除该输入的所有网格|[公理](audit/entries.tsv#L38)|
|P07.10|显式否定统一界|有已验证反例|[`no_quality_constant`](Proofs/QualityObstruction.lean)|包含单连通、六面、可填|[公理](audit/entries.tsv#L39)|
|P07.11|正则类非空|仅特例|[`SJ.regular_nonempty`](Proofs/RegularQuality.lean)|0 < η ≤ 1/12，单位立方体 H = 1，质量 1|[公理](audit/entries.tsv#L40)|
|P07.12|单个正则输入的联合界|已闭合|[`regular_instance_bound`](Proofs/PlanarJacobian.lean)|同一网格 H ≤ 771136 F，正数后选|[公理](audit/entries.tsv#L70)|
|P08.1|普通立方体化|已闭合|[`Lift.ordinary`](Proofs/LiftVertices.lean)|Admissible，无提升结论|[公理](audit/entries.tsv#L103)|
|P08.2|真实六面体和零提升|仅特例|[`Lift.six_input`](Proofs/LiftVertices.lean)|HexSupport.Planes 支撑数据|[公理](audit/entries.tsv#L43)|
|P08.3|由顶点推出全单元支撑|已闭合|[`Lift.from_vertices`](Proofs/LiftVertices.lean)|两仿射函数在全部八角点比较|[公理](audit/entries.tsv#L41)|
|P08.4|固定网格的有限线性约束|已闭合|[`Lift.vertex_iff`](Proofs/LiftCertificate.lean)|D、S、凸、固定 Mesh，充要条件|[公理](audit/entries.tsv#L77)|
|P08.5|有理扭腰网格上的提升系统|仅特例|[`Lift.warped_system`](Proofs/LiftCertificate.lean)|存在这样的网格及判据，没有断言可行|[公理](audit/entries.tsv#L78)|
|P08.6|严格负提升的全部三维面|已闭合|[`Lift.facets`](Proofs/AlmostCubical.lean)|D、Mesh、RegularLift、内点严格负|[公理](audit/entries.tsv#L44)|
|P08.7|由负提升得到四多胞体|已闭合|[`Lift.lift_to_polytope`](Proofs/AlmostCubical.lean)|D、Mesh、RegularLift、内点严格负|[公理](audit/entries.tsv#L45)|
|P08.8|恒零或严格负|已闭合|[`Lift.degenerate_or_negative`](Proofs/AlmostCubical.lean)|D、RegularLift，边界等高为零|[公理](audit/entries.tsv#L73)|
|P08.9|零提升的棱柱处理|仅特例|[`Lift.Prism.build`](Proofs/AlmostCubical.lean)|Admissible 和组合立方体面格|[公理](audit/entries.tsv#L72)|
|P08.10|消去严格负前提|已闭合|[`Lift.from_regular`](Proofs/AlmostCubical.lean)|Admissible、Mesh、RegularLift，含零提升|[公理](audit/entries.tsv#L75)|
|P08.11|5.9 的三维结论蕴含 5.8 的三维结论|已闭合|[`Lift.four_of_three`](Proofs/AlmostCubical.lean)|蕴含本身，未断言前件|[公理](audit/entries.tsv#L76)|
|P08.13|任意三维真实面输入的四维多胞体|条件结果|[`Lift.four_of_three`](Proofs/AlmostCubical.lean)|需 Lift.SchlegelTarget 或直接构造|[公理](audit/entries.tsv#L76)|
|P09.1|有理输入编码覆盖|已闭合|[`encode_rational`](Proofs/HexGF2.lean)|D、S、RationalSurface，使用 Lean 既约 ℚ 和索引|[公理](audit/entries.tsv#L46)|
|P09.2|解码保持有理性及面数|已闭合|[`Represents.spec`](Proofs/HexGF2.lean)|合法承诺|[公理](audit/entries.tsv#L79)|
|P09.3|完整表面确定实体|已闭合|[`surface_unique`](Proofs/IdentifyRegion.lean)|两合法实体具有同一 S，允许空腔|[公理](audit/entries.tsv#L47)|
|P09.4|合法编码唯一确定实体和边界|已闭合|[`Represents.unique_input`](Proofs/IdentifyRegion.lean)|同一编码，两份 Represents|[公理](audit/entries.tsv#L48)|
|P09.5|相容剖分方程与第二奇偶条件|已闭合|[`hex_gf2_iff`](Proofs/HexGF2.lean)|D、完整 Compatible|[公理](audit/entries.tsv#L49)|
|P09.6|相容剖分完整可填判据|已闭合|[`mesh_iff_gf2`](Proofs/HexGF2.lean)|另验面数，Lists|[公理](audit/entries.tsv#L50)|
|P09.7|相容四面体表存在|已闭合|[`table_exists`](Proofs/TetEncoding.lean)|给定 Compatible，经典选取编号|[公理](audit/entries.tsv#L52)|
|P09.8|输入表可执行判定|已闭合|[`TetTable.decide_given_tets`](Proofs/DecideHex.lean)|D、Lists、给定正确建模的表|[公理](audit/entries.tsv#L51)|
|P09.9|有解或矛盾证书|已闭合|[`Elim.correct`](Proofs/Elimination.lean)|任意有限布尔矩阵，结构递归|[公理](audit/entries.tsv#L53)|
|P09.10|可解性返回值|已闭合|[`Elim.feasible_iff`](Proofs/Elimination.lean)|任意有限布尔矩阵|[公理](audit/entries.tsv#L54)|
|P09.11|矛盾证书长度|已闭合|[`Elim.certificate_length`](Proofs/HexCost.lean)|至多 n+1 个行号|[公理](audit/entries.tsv#L81)|
|P09.12|原边和对角线在细分中成路|已闭合|[`Subdivision.paths`](Proofs/EdgeSubdivision.lean)|任意 Refined，允许重复|[公理](audit/entries.tsv#L83)|
|P09.13|整路径异或约束充要|已闭合|[`Subdivision.split_iff`](Proofs/EdgeSubdivision.lean)|D、Refined、对应路径|[公理](audit/entries.tsv#L84)|
|P09.14|细分表判定原边界|已闭合|[`Subdivision.Table.decide_refined`](Proofs/EdgeSubdivision.lean)|D、Lists、给定经 Models 验证的表|[公理](audit/entries.tsv#L87)|
|P09.15|布尔门计数|已闭合|[`Elim.counted_spec`](Proofs/HexCost.lean)|只计消元、回代、证书的 AND 和 XOR|[公理](audit/entries.tsv#L55)|
|P09.15a|只给边界时的严格核点特例|仅特例|[`checkRadial_iff`](Proofs/TetEncoding.lean)|合法输入承诺且 HasKernel，不验证该承诺|[公理](audit/entries.tsv#L101)|
|P09.15b|合法输入必有中间表|已闭合|[`Subdivision.available`](Proofs/EdgeSubdivision.lean)|数学存在性，不提供可执行构造|[公理](audit/entries.tsv#L99)|
|P09.15c|从中间表构造到最终判定的归约|条件结果|[`Subdivision.correct_with`](Proofs/EdgeSubdivision.lean)|给定满足 Builds 的程序|[公理](audit/entries.tsv#L100)|
