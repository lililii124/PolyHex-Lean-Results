import WarpedExample
import GeometricToTopological
import ReflexHex
import PLBall
import RegularQuality
import AlmostCubical
import TetEncoding
import IdentifyRegion
import HexCost
import EdgeSubdivision
import LiftCertificate
import JacobianBound

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

/- External type checks. The following are consumers of the public interfaces. -/
section
example (d : Domain K) (s : Surface K B) : (∃ C : Finset (Set X), Mesh K B C) ↔ Cycles K B := mesh_iff_cycles d s
example (p : Bicuboid B) : B.card = 10 := bicuboid_card p
example (p : Bicuboid B) : ∃ c : X → Bool, ∀ x y, Edge B {x,y} → c x ≠ c y :=
  bicuboid_coloring p
example (d : Domain K) (s : Surface K B) (p : Bicuboid B) : ∃ C : Finset (Set X), Mesh K B C := bicuboid_fill d s p
example (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) (p : WarpedBicuboid B) :
    ∃ C : Finset (Set X), Mesh K B C := warped_bicuboid_exists d s cv p
example : ∃ K B, Domain K ∧ Surface K B ∧ Convex ℝ K ∧ WarpedBicuboid B ∧ RationalSurface B :=
  Warp.rational_warped_input
example (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) (p : Bicuboid B) :
    ∃ δ T, Triangulation K B δ T ∧ T.card = 20 ∧
      ∃ C, Mesh K B C ∧ C.card ≤ 7711360 ∧ (RationalSurface B → RationalMesh C) :=
  bicuboid_convex_bound d s cv p
example (d : Domain K) (s : Surface K B) (tight : ∀ K B, Domain K → Surface K B → HasKernel K → B.card % 2 = 0 →
    ∃ C, Mesh K B C ∧ C.card ≤ 16108 * B.card) (cv : Convex ℝ K) (p : Bicuboid B) :
    ∃ C, Mesh K B C ∧ C.card ≤ 161080 := bicuboid_bound_of_reduction tight d s cv p

example (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) (p : Cycles K B) :
    ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card := convex_size_of_cycles d s cv p
example (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) (feas : ∃ C, Mesh K B C) :
    ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card := convex_bound_if_feasible d s cv feas
example (d : Domain K) (s : Surface K B) (k : HasKernel K) (even : B.card % 2 = 0) :
    ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card ∧ (RationalSurface B → RationalMesh C) :=
  kernel_even_bound d s k even
example (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) (even : B.card % 2 = 0) (small : B.card ≤ 40) :
    ∃ C, Mesh K B C ∧ C.card ≤ 30845440 := convex40_uniform d s cv even small
example (A : Finset Tuple) (a : Surface CubeExample.cube A)
    (even : A.card % 2 = 0) (small : A.card ≤ 40) :
    ∃ C : Finset (Set X), Mesh CubeExample.cube A C ∧ C.card ≤ 30845440 :=
  cube40_uniform A a even small
example : ¬ ∀ N : ℕ, ∃ A : Finset Tuple,
    (Surface CubeExample.cube A ∧ A.card % 2 = 0 ∧ A.card ≤ 40) ∧
    (∃ C, Mesh CubeExample.cube A C) ∧
    ∀ C, Mesh CubeExample.cube A C → C.card > N := cube_not_unbounded
example (tight : ∀ K B, Domain K → Surface K B → HasKernel K → B.card % 2 = 0 →
    ∃ C, Mesh K B C ∧ C.card ≤ 16108 * B.card) :
    ∀ A, Surface CubeExample.cube A → A.card % 2 = 0 → A.card ≤ 40 →
    ∃ C, Mesh CubeExample.cube A C ∧ C.card ≤ 644320 := cube40_of_reduction tight

example (d : Domain K) (t : TopologicalFill K B) : Cycles K B := topological_to_cycles d t
example (d : Domain K) (s : Surface K B) : TopologicalFill K B ↔ ∃ C : Finset (Set X), Mesh K B C :=
  topological_iff_geometric d s
example : ¬ ∃ K B, Domain K ∧ Surface K B ∧ TopologicalFill K B ∧ ¬ ∃ C, Mesh K B C :=
  no_topological_counterexample
example : TopologicalFill Warp.solid Warp.skin := by
  obtain ⟨C,m,_⟩ := Warp.example_mesh
  exact geometric_to_topological Warp.surface ⟨C,m⟩

example (s : Surface K B) : (rawEdges B).card = 2 * B.card := edge_count s
example (cv : Convex ℝ K) : reflexCount K B = 0 := convex_reflex_count cv B
example (d : Domain K) (s : Surface K B) (ker : HasKernel K) (δ : Tuple → Bool) :
    ∃ T, Triangulation K B δ T ∧ T.card ≤ 2 * (B.card + reflexCount K B ^ 2) :=
  compatible_kernel_size d s ker δ
example (d : Domain K) (s : Surface K B) (ker : HasKernel K) (even : B.card % 2 = 0) :
    ∃ C, Mesh K B C ∧ C.card ≤ 771136 * (B.card + reflexCount K B ^ 2) :=
  kernel_reflex_bound d s ker even
example (t : ∃ a : ℕ, 0 < a ∧ ∀ K B, Domain K → Surface K B →
    ∃ δ T, Triangulation K B δ T ∧ T.card ≤ a * (B.card + reflexCount K B ^ 2)) :
    ∃ b : ℕ, 0 < b ∧ ∀ K B, Domain K → Surface K B → Cycles K B →
      ∃ C, Mesh K B C ∧ C.card ≤ b * (B.card + reflexCount K B ^ 2) :=
  reflex_hex_of_tets t

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped Classical in
example (d : Domain K) (e : ↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1))
    (T : Finset (Set X)) (edges : ∀ u ∈ T, Edge B u) (even : Unordered.EvenDegrees T)
    {q : ℕ} (Q : Grid K B.card q) (L : Lists Q B) :
    ∃ faces : Fin B.card → Bool, ∀ j, Parity.dot (faceIncidence Q j) faces =
      decide (Q.edgePair j ∈ T) := sphere_cycles d e T edges even Q L
example (d : Domain K) (s : Surface K B) (home : Nonempty (↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : E) 1))) (even : B.card % 2 = 0) :
    ∃ C : Finset (Set X), Mesh K B C := sphere_surface_fill d s home even
example (ex : ∀ A, PL.Sphere A → PL.Extension A) :
    ∀ A, PL.Sphere A → A.card % 2 = 0 →
    ∃ D, Domain D ∧ Surface D A ∧ PL.Ball D ∧ ∃ C, Mesh D A C :=
  PL.reduce_schoenflies ex
example : ∃ A, PL.Sphere A ∧ A.card = 6 ∧ PL.Extension A := PL.cube_sphere
end

section
example (p : Corner → X) (x : X) (i : Fin 3) (r : ℝ) :
    SJ.trilinear p (Function.update x i r) =
    SJ.trilinear p (Function.update x i 0) + r • SJ.column p x i := SJ.affine_line p x i r
example (ε : ℝ) (pos : 0 < ε) :
    ∃ K B, Domain K ∧ Surface K B ∧ Convex ℝ K ∧ SimplyConnectedSpace ↥K ∧
      B.card = 6 ∧ (∃ C, Mesh K B C) ∧ ∀ C, Mesh K B C →
      ∃ A ∈ C, ∀ c : HexCell, c.body = A → ∃ x ∈ CubeExample.cube, SJ.scaled c.corner x < ε :=
  no_uniform_sj ε pos
example : ¬ ∃ r : ℝ, 0 < r ∧ ∀ K B, Domain K → Surface K B → Convex ℝ K →
    SimplyConnectedSpace ↥K → B.card = 6 → (∃ C, Mesh K B C) →
    ∃ C, Mesh K B C ∧ SJ.Good C r := no_quality_constant
example {η : ℝ} (pos : 0 < η) (small : η ≤ 1/12) :
    ∃ K B, SJ.Regular η K B ∧ 0 < η ∧ ∃ C, Mesh K B C ∧ C.card = 1 ∧ SJ.Good C 1 :=
  SJ.regular_nonempty pos small
example {η} (a : SJ.Regular η K B) : ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card :=
  SJ.regular_size a
end

section
open Lift
example (a : Admissible K B) : ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card := ordinary a
example {p : Corner → X} (P : HexSupport.Planes p) :
    ∃ A, Admissible P.cell.body A ∧ A.card = 6 ∧
    ∃ C, Mesh P.cell.body A C ∧ RegularLift P.cell.body C (fun _ => 0) := six_input P
example {g l : X → ℝ} (hg : Aff g) (hl : Aff l) (c : HexCell)
    (le : ∀ u, g (c.corner u) ≤ l (c.corner u)) :
    (∀ x ∈ c.body, g x ≤ l x) ∧ equalizer c.body l g =
    convexHull ℝ (range c.corner ∩ {x | l x = g x}) := from_vertices hg hl c le
example {C : Finset (Set X)} {h : X → ℝ} (m : Mesh K B C) (r : RegularLift K C h)
    (neg : ∀ x ∈ interior K, h x < 0) (d : Domain K) :
    Poly4 (slab K h) ∧ Facet4 (slab K h) (Lift.top K) ∧
      ∀ S, Facet4 (slab K h) S → S ≠ Lift.top K →
        Nonempty (Poset4 S ≃o FacePoset CubeExample.cube) := lift_to_polytope m r neg d
example {C : Finset (Set X)} {h : X → ℝ} (m : Mesh K B C) (r : RegularLift K C h)
    (neg : ∀ x ∈ interior K, h x < 0) (d : Domain K) (S : Set Y) :
    Facet4 (slab K h) S ↔ S = Lift.top K ∨ ∃ A ∈ C, S = graph h A := facets m r neg d S
end

section
example (d : Domain K) (s : Surface K B) (p : RationalSurface B) :
    ∃ w : HexInput, Represents w K B := encode_rational d s p
example {w : HexInput} (s : Represents w K B) :
    RationalSurface B ∧ B.card = w.nf := s.spec
example {w : HexInput} {D : Set X} {A : Finset Tuple}
    (s : Represents w K B) (t : Represents w D A) : K = D ∧ B = A := s.unique_input t

variable {F q N v : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
example (t : Compatible Q diag N) (d : Domain K) :
    (∃ φ, ClosedBits t φ) ↔ Singular.EvenBoundaries K Q.edges := hex_gf2_iff t d
example (t : Compatible Q diag N) : ∃ v, ∃ D : TetTable F q N v, D.Models t := table_exists t
example (t : Compatible Q diag N) (d : Domain K) (L : Lists Q B) :
    (∃ C, Mesh K B C) ↔ F % 2 = 0 ∧ ∃ φ, ClosedBits t φ := mesh_iff_gf2 t d L
example (t : Compatible Q diag N) (D : TetTable F q N v) (m : D.Models t)
    (d : Domain K) (L : Lists Q B) : D.check = true ↔ ∃ C, Mesh K B C :=
  D.decide_given_tets m d L
example : ∃ v, ∃ D : TetTable 6 12 12 v, D.check = true ∧
    ∃ t : Compatible CubeExample.grid (fun _ => false) 12, D.Models t := table_test_cube

variable {m n : ℕ} (A : Fin m → Fin n → Bool) (b : Fin m → Bool)
example : Elim.feasible A b = true ↔ ∃ x : Fin n → Bool, ∀ i, Parity.dot (A i) x = b i :=
  Elim.feasible_iff A b
example (l : List (Fin m)) (h : Elim.solve A b = .inr l) :
    ((∀ j, Parity.total l (fun i => A i j) = false) ∧ Parity.total l b = true) ∧
    l.length ≤ n+1 := Elim.certificate_length A b l h
example : (Elim.counted A b).1 = Elim.solve A b ∧ (Elim.counted A b).2 ≤ 2 * (m+1) * n^2 :=
  Elim.counted_spec A b
example : Elim.feasible (m:=2) (n:=1) (fun _ _ => true) (fun i => decide (i.val = 1)) = false := by decide
example : Elim.feasible (m:=2) (n:=2) (fun i j => decide (i = j)) (fun _ => true) = true := by decide
end


section
example (t : ReflexTetTarget) :
    ∃ b : ℕ, 0 < b ∧ ∀ K B, Domain K → Surface K B →
      Nonempty (↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : X) 1)) → B.card % 2 = 0 →
      ∃ C, Mesh K B C ∧ C.card ≤ b * (B.card + reflexCount K B ^ 2) := sphere_reflex_of_tets t
example (e : Set X) (lc : ∀ x y, x ≠ y → e = {x,y} →
    ∃ r : ℝ, 0 < r ∧ Convex ℝ (K ∩ Metric.ball ((1/2:ℝ) • (x+y)) r)) : ¬ Reflex K e :=
  locally_convex_not_reflex e lc

open SJ SJ.Bounds
example (c : HexCell) (o : 0 < jac c.corner 0) (x : X) (h : x ∈ CubeExample.cube) :
    0 < jac c.corner x ∧ ∀ j, 0 < len (column c.corner x j) := planar_hex_positive c o x h
example (p : Corner → X) (i) {x} (h : x ∈ CubeExample.cube) :
    column p x i ∈ convexHull ℝ (range fun u => column p (CubeExample.corner u) i) :=
  column_edges p i h
example (c : HexCell) (o : Oriented c.corner) :
    ∃ n : ℕ, ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      (∀ k : Index n, ∀ u v w, m ≤ det (column c.corner (sample k u) 0)
        (column c.corner (sample k v) 1) (column c.corner (sample k w) 2)) ∧
      ∀ u i j, |(c.corner (HexSupport.flip u i)-c.corner u) j| ≤ M := SJ.Bounds.complete c o
example {p : Corner → X} {n : ℕ} {m M : ℝ} (q : ∀ k : Index n, ∀ u v w,
    m ≤ mixed p (sample k u) (sample k v) (sample k w)) (pm : 0 < m)
    (h : ∀ u i j, |(p (HexSupport.flip u i)-p u) j| ≤ M) (pos : 0 < M) {x}
    (hx : x ∈ CubeExample.cube) : m / (2*M)^3 ≤ scaled p x := scaled_bound q pm h pos hx
example {C} (a : Mesh K B C) : ∃ r : ℝ, 0 < r ∧ ∀ A ∈ C, ∃ c : HexCell,
    c.body = A ∧ Oriented c.corner ∧ ∀ u ∈ CubeExample.cube, r ≤ scaled c.corner u :=
  mesh_positive a
example {η : ℝ} (a : Regular η K B) :
    ∃ C, Mesh K B C ∧ C.card ≤ 771136 * B.card ∧ ∃ r : ℝ, 0 < r ∧ Good C r :=
  regular_instance_bound a
end

section
open Lift
example (a : Admissible K B) (hex : Nonempty (FacePoset K ≃o FacePoset CubeExample.cube)) :
    Almost K (K ×ˢ Icc (0:ℝ) 1) := Prism.build a hex
example {C h} (m : Mesh K B C) (r : RegularLift K C h) (a : Admissible K B) :
    ∃ Q, Poly4 Q ∧ Facet4 Q (Lift.top K) ∧ ∀ S, Facet4 Q S → S ≠ Lift.top K →
      Nonempty (Poset4 S ≃o FacePoset CubeExample.cube) := from_regular a m r
example (t : ∀ K B, Admissible K B → ∃ C h, Mesh K B C ∧ RegularLift K C h) :
    ∀ K B, Admissible K B → ∃ Q, Almost K Q := four_of_three t
example {C} (m : Mesh K B C) (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) :
    (∃ h, RegularLift K C h) ↔ ∃ c : Coefficients C, VertexSystem B c := vertex_iff m d s cv
example : ∃ C, Mesh Warp.solid Warp.skin C ∧ C.card ≤ 7711360 ∧ RationalMesh C ∧
    ((∃ h, RegularLift Warp.solid C h) ↔ ∃ c : Coefficients C, VertexSystem Warp.skin c) :=
  warped_system
end

section
open Subdivision
variable {F q N v : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Refined Q diag N) (ps : Paths t)
example : Nonempty (Paths t) := paths t
example (d : Domain K) :
    (∃ φ : X → X → Bool, SplitBits ps φ) ↔ Singular.EvenBoundaries K Q.edges := split_iff ps d
example (d : Domain K) (l : Lists Q B) :
    (∃ C, Mesh K B C) ↔ F % 2 = 0 ∧ ∃ φ, SplitBits ps φ := mesh_iff_split ps d l
example : ∃ n, ∃ D : Table F q N n, D.Models ps := Table.encode ps
example (D : Table F q N v) (h : D.Models ps) (d : Domain K) (l : Lists Q B) :
    D.check = true ↔ ∃ C, Mesh K B C := D.decide_refined h d l
end

#print Domain
#print Surface
#print StrictPlanar
#print Grid
#print Compatible
#print Triangulation
#print Mesh
#print Cycles
#print Edge
#print Unordered.EvenDegrees
#print Unordered.Bounds
#print HasKernel
#print RationalSurface
#print panelVertex
#print readAt
#print panelTuple
#print PanelList
#print Bicuboid
#print WarpedBicuboid
#print Warp.v
#print Warp.solid
#print StrictKernelTarget
#print Cube40
#print CubeUnbounded
#print CurvedCell
#print CurvedCell.region
#print CurvedCell.link
#print TopoTable
#print TopologicalFill
#print FacetChart.coord
#print FacetChart.rows
#print Atlas
#print rawEdges
#print crossSection
#print Reflex
#print reflexCount
#print ReflexTetTarget
#print ReflexHexTarget
#print FaceSum
#print ExactBoundaryBits
#print PL.FiniteAffine
#print PL.PLIso
#print PL.Sphere
#print PL.Extension
#print PL.Ball
#print SJ.trilinear
#print SJ.column
#print SJ.det
#print SJ.len
#print SJ.jac
#print SJ.denom
#print SJ.scaled
#print SJ.Oriented
#print SJ.PositiveTarget
#print SJ.Regular
#print SJ.RegularTarget
#print Lift.Admissible
#print Lift.RegularLift
#print Lift.slab
#print Lift.Facet4
#print Lift.Almost
#print Lift.SchlegelTarget
#print Lift.FourTarget
#print HexInput
#print HexInput.xyz
#print Represents
#print ValidInput
#print ClosedBits
#print TetTable
#print TetTable.Models
#print TetTable.lhs
#print TetTable.mat
#print TetTable.check
#print Elim.solve
#print Elim.Accepts
#print Elim.counted

#check mesh_iff_cycles
#print mesh_iff_cycles
#print axioms mesh_iff_cycles
#check mesh_of_even_bipartite
#print mesh_of_even_bipartite
#print axioms mesh_of_even_bipartite
#check kernel_tets
#print kernel_tets
#print axioms kernel_tets
#check bicuboid_card
#print bicuboid_card
#print axioms bicuboid_card
#check bicuboid_coloring
#print bicuboid_coloring
#print axioms bicuboid_coloring
#check bicuboid_fill
#print bicuboid_fill
#print axioms bicuboid_fill
#check warped_bicuboid_exists
#print warped_bicuboid_exists
#print axioms warped_bicuboid_exists
#check Warp.rational_warped_input
#print Warp.rational_warped_input
#print axioms Warp.rational_warped_input
#check Warp.example_mesh
#print Warp.example_mesh
#print axioms Warp.example_mesh
#check bicuboid_convex_bound
#print bicuboid_convex_bound
#print axioms bicuboid_convex_bound
#check bicuboid_bound_of_reduction
#print bicuboid_bound_of_reduction
#print axioms bicuboid_bound_of_reduction
#check convex_size_of_cycles
#print convex_size_of_cycles
#print axioms convex_size_of_cycles
#check convex_bound_if_feasible
#print convex_bound_if_feasible
#print axioms convex_bound_if_feasible
#check convex40_uniform
#print convex40_uniform
#print axioms convex40_uniform
#check cube40_uniform
#print cube40_uniform
#print axioms cube40_uniform
#check cube_not_unbounded
#print cube_not_unbounded
#print axioms cube_not_unbounded
#check cube40_of_reduction
#print cube40_of_reduction
#print axioms cube40_of_reduction
#check FacetChart.image_face
#print FacetChart.image_face
#print axioms FacetChart.image_face
#check topological_to_cycles
#print topological_to_cycles
#print axioms topological_to_cycles
#check geometric_to_topological
#print geometric_to_topological
#print axioms geometric_to_topological
#check topological_to_geometric
#print topological_to_geometric
#print axioms topological_to_geometric
#check topological_iff_geometric
#print topological_iff_geometric
#print axioms topological_iff_geometric
#check no_topological_counterexample
#print no_topological_counterexample
#print axioms no_topological_counterexample
#check edge_count
#print edge_count
#print axioms edge_count
#check convex_reflex_count
#print convex_reflex_count
#print axioms convex_reflex_count
#check compatible_kernel_size
#print compatible_kernel_size
#print axioms compatible_kernel_size
#check kernel_reflex_bound
#print kernel_reflex_bound
#print axioms kernel_reflex_bound
#check reflex_hex_of_tets
#print reflex_hex_of_tets
#print axioms reflex_hex_of_tets
#check sphere_face_span
#print sphere_face_span
#print axioms sphere_face_span
#check sphere_cycles
#print sphere_cycles
#print axioms sphere_cycles
#check sphere_surface_fill
#print sphere_surface_fill
#print axioms sphere_surface_fill
#check Radial.kernel_sphere
#print Radial.kernel_sphere
#print axioms Radial.kernel_sphere
#check PL.from_extension
#print PL.from_extension
#print axioms PL.from_extension
#check PL.cube_sphere
#print PL.cube_sphere
#print axioms PL.cube_sphere
#check SJ.affine_line
#print SJ.affine_line
#print axioms SJ.affine_line
#check SJ.bad_angle
#print SJ.bad_angle
#print axioms SJ.bad_angle
#check no_uniform_sj
#print no_uniform_sj
#print axioms no_uniform_sj
#check no_quality_constant
#print no_quality_constant
#print axioms no_quality_constant
#check SJ.regular_nonempty
#print SJ.regular_nonempty
#print axioms SJ.regular_nonempty
#check Lift.from_vertices
#print Lift.from_vertices
#print axioms Lift.from_vertices
#check Lift.strict_from_vertices
#print Lift.strict_from_vertices
#print axioms Lift.strict_from_vertices
#check Lift.six_input
#print Lift.six_input
#print axioms Lift.six_input
#check Lift.facets
#print Lift.facets
#print axioms Lift.facets
#check Lift.lift_to_polytope
#print Lift.lift_to_polytope
#print axioms Lift.lift_to_polytope
#check encode_rational
#print encode_rational
#print axioms encode_rational
#check surface_unique
#print surface_unique
#print axioms surface_unique
#check Represents.unique_input
#print Represents.unique_input
#print axioms Represents.unique_input
#check hex_gf2_iff
#print hex_gf2_iff
#print axioms hex_gf2_iff
#check mesh_iff_gf2
#print mesh_iff_gf2
#print axioms mesh_iff_gf2
#check TetTable.decide_given_tets
#print TetTable.decide_given_tets
#print axioms TetTable.decide_given_tets
#check table_exists
#print table_exists
#print axioms table_exists
#check Elim.correct
#print Elim.correct
#print axioms Elim.correct
#check Elim.feasible_iff
#print Elim.feasible_iff
#print axioms Elim.feasible_iff
#check Elim.counted_spec
#print Elim.counted_spec
#print axioms Elim.counted_spec
#print TheoremOne
#print TopologicalTarget
#print PL.SchoenfliesTarget
#print PL.EmbeddedTarget
#print SJ.Good
#print SJ.SharpTarget
#print SJ.Diameter
#print SJ.Sign.Bal
#print SJ.Sign.weight
#print SJ.Bounds.node
#print SJ.Bounds.sample
#print SJ.Bounds.Pass
#print SJ.Bounds.EdgeBound
#print Lift.Coefficients
#print Lift.Coefficients.eval
#print Lift.VertexSystem
#print Lift.Prism.patch
#print Lift.Poly4
#print Lift.Proper4
#print Lift.Poset4
#print Lift.TrueFacets
#print Decides
#print GF2Stage
#print Subdivision.Route
#print Subdivision.Paths
#print Subdivision.SplitBits
#print Subdivision.Table
#print Subdivision.Table.Models
#print Subdivision.Table.pathRow
#print Subdivision.Table.matrix
#print Subdivision.Table.check
#check kernel_even_bound
#print kernel_even_bound
#print axioms kernel_even_bound
#check sphere_surface_cycles
#print sphere_surface_cycles
#print axioms sphere_surface_cycles
#check PL.reduce_schoenflies
#print PL.reduce_schoenflies
#print axioms PL.reduce_schoenflies
#check sphere_reflex_of_tets
#print sphere_reflex_of_tets
#print axioms sphere_reflex_of_tets
#check locally_convex_not_reflex
#print locally_convex_not_reflex
#print axioms locally_convex_not_reflex
#check SJ.Sign.cut_star
#print SJ.Sign.cut_star
#print axioms SJ.Sign.cut_star
#check SJ.Sign.rigid
#print SJ.Sign.rigid
#print axioms SJ.Sign.rigid
#check SJ.Sign.directed
#print SJ.Sign.directed
#print axioms SJ.Sign.directed
#check SJ.Sign.nonsingular
#print SJ.Sign.nonsingular
#print axioms SJ.Sign.nonsingular
#check planar_hex_positive
#print planar_hex_positive
#print axioms planar_hex_positive
#check mesh_positive
#print mesh_positive
#print axioms mesh_positive
#check SJ.Bounds.column_edges
#print SJ.Bounds.column_edges
#print axioms SJ.Bounds.column_edges
#check SJ.Bounds.scaled_bound
#print SJ.Bounds.scaled_bound
#print axioms SJ.Bounds.scaled_bound
#check SJ.Bounds.complete
#print SJ.Bounds.complete
#print axioms SJ.Bounds.complete
#check regular_instance_bound
#print regular_instance_bound
#print axioms regular_instance_bound
#check Lift.Prism.quad_iso
#print Lift.Prism.quad_iso
#print axioms Lift.Prism.quad_iso
#check Lift.Prism.build
#print Lift.Prism.build
#print axioms Lift.Prism.build
#check Lift.degenerate_or_negative
#print Lift.degenerate_or_negative
#print axioms Lift.degenerate_or_negative
#check Lift.flat_cell
#print Lift.flat_cell
#print axioms Lift.flat_cell
#check Lift.from_regular
#print Lift.from_regular
#print axioms Lift.from_regular
#check Lift.four_of_three
#print Lift.four_of_three
#print axioms Lift.four_of_three
#check Lift.vertex_iff
#print Lift.vertex_iff
#print axioms Lift.vertex_iff
#check Lift.warped_system
#print Lift.warped_system
#print axioms Lift.warped_system
#check Represents.spec
#print Represents.spec
#print axioms Represents.spec
#check table_test_cube
#print table_test_cube
#print axioms table_test_cube
#check Elim.certificate_length
#print Elim.certificate_length
#print axioms Elim.certificate_length
#check Subdivision.exists_route
#print Subdivision.exists_route
#print axioms Subdivision.exists_route
#check Subdivision.paths
#print Subdivision.paths
#print axioms Subdivision.paths
#check Subdivision.split_iff
#print Subdivision.split_iff
#print axioms Subdivision.split_iff
#check Subdivision.mesh_iff_split
#print Subdivision.mesh_iff_split
#print axioms Subdivision.mesh_iff_split
#check Subdivision.Table.encode
#print Subdivision.Table.encode
#print axioms Subdivision.Table.encode
#check Subdivision.Table.decide_refined
#print Subdivision.Table.decide_refined
#print axioms Subdivision.Table.decide_refined

section
open Aperture
example {e} (d : Domain K) (s : Surface K B) (orig : Edge B e) :
    Reflex K e ↔ ∃ x y, x ≠ y ∧ e = {x,y} ∧
    (let m := (1/2:ℝ) • (x+y)
     (∀ r : ℝ, 0 < r → ∃ z ∈ Metric.ball m r, (∑ j, (y j-x j)*(z j-m j)) = 0 ∧ z ∉ K) ∧
     ∃ w : X, w ≠ 0 ∧ (∑ j, (y j-x j)*w j) = 0 ∧ ∃ r : ℝ, 0 < r ∧
       ∀ t : ℝ, 0 < t → t ≤ r → m+t • w ∈ interior K ∧ m-t • w ∈ interior K) :=
  reflex_iff_angle d s orig

variable {p : Corner → Fin 3 → ℚ}
example {n : ℕ} {m M : ℚ} (ok : SJ.Bounds.Rational.test p n m M = true) :
    0 < (m:ℝ)/(2*(M:ℝ))^3 ∧ ∀ x ∈ CubeExample.cube,
    (m:ℝ)/(2*(M:ℝ))^3 ≤ SJ.scaled (fun u j => p u j) x :=
  SJ.Bounds.Rational.sound ok
example (c : HexCell) (hp : c.corner = fun u j => (p u j:ℝ)) (o : 0 < SJ.jac c.corner 0) :
    ∃ n m M, SJ.Bounds.Rational.test p n m M = true := SJ.Bounds.Rational.exists_test c hp o
end

example : Reflex {z | z 0 ≤ 0 ∨ z 1 ≤ 0} {![0,0,(-1:ℝ)],![0,0,(1:ℝ)]} :=
  Aperture.reentrant_section
example {x y : X} (d : Domain K) (s : Surface K B) (orig : Edge B {x,y}) (ne : x ≠ y)
    {L : X →ₗ[ℝ] ℝ} (nz : L ≠ 0) (flat : ∀ A ∈ B, (1/2:ℝ) • (x+y) ∈ body A →
      ∀ z ∈ body A, L z = L ((1/2:ℝ) • (x+y))) : ¬ Reflex K {x,y} :=
  Aperture.flat_seam d s orig ne nz flat

#print Aperture.WiderThanPi
#check Aperture.flat_seam
#print Aperture.flat_seam
#print axioms Aperture.flat_seam
#check Aperture.reentrant_section
#print Aperture.reentrant_section
#print axioms Aperture.reentrant_section
#print SJ.Bounds.Rational.test
#print SJ.Bounds.Rational.embed
#print SJ.Bounds.Rational.point
#check Aperture.reflex_iff_angle
#print Aperture.reflex_iff_angle
#print axioms Aperture.reflex_iff_angle
#check SJ.Bounds.Rational.test_iff
#print SJ.Bounds.Rational.test_iff
#print axioms SJ.Bounds.Rational.test_iff
#check SJ.Bounds.Rational.sound
#print SJ.Bounds.Rational.sound
#print axioms SJ.Bounds.Rational.sound
#check SJ.Bounds.Rational.exists_test
#print SJ.Bounds.Rational.exists_test
#print axioms SJ.Bounds.Rational.exists_test

section
open PL PL.Star
example {S T : Set X} {z w : X} (s : RadialSkin S z) (t : RadialSkin T w)
    (a : PLIso S T) : ∃ e : X ≃ₜ X, e '' S = T ∧ e '' Cone.cone z S = Cone.cone w T ∧
      FiniteAffine (Cone.cone z S) e ∧ FiniteAffine (Cone.cone w T) e.symm := ambient s t a
example (s : PL.Sphere B) (r : ∃ z, z ∉ carrier B ∧ ∀ u : X, u ≠ 0 →
    ∃! t : ℝ, 0 < t ∧ z + t • u ∈ carrier B) (e : B.card % 2 = 0) :
    ∃ D, Domain D ∧ Surface D B ∧ PL.Ball D ∧ ∃ C, Mesh D B C := by
  obtain ⟨z,off,rad⟩ := r
  exact cubification s ⟨z,off,rad⟩ e
example : ∃ A, PL.Sphere A ∧ A.card = 6 ∧ ∃ z, RadialSkin (carrier A) z := example_skin
end
#print PL.Star.RadialSkin
#print PL.Star.Along
#check PL.Star.ambient
#print PL.Star.ambient
#print axioms PL.Star.ambient
#check PL.Star.extension
#print PL.Star.extension
#print axioms PL.Star.extension
#check PL.Star.cubification
#print PL.Star.cubification
#print axioms PL.Star.cubification
#check PL.Star.example_skin
#print PL.Star.example_skin
#print axioms PL.Star.example_skin
example : ∃ A, (Surface CubeExample.cube A ∧ A.card % 2 = 0 ∧ A.card ≤ 40) ∧
    RationalSurface A ∧ A.card = 6 := cube40_example
#check cube40_example
#print cube40_example
#print axioms cube40_example

section
open Subdivision
example {w} (a : Represents w K B) : ∃ D : Pack,
    ∃ G : Grid K D.faces D.sides, Lists G B ∧ ∃ δ, ∃ u : Refined G δ D.cells,
      ∃ ps : Paths u, D.table.Models ps := available a
example (build : HexInput → Pack)
    (ok : ∀ w K B, Represents w K B → (build w).Realizes K B) :
    ∀ w K B, Represents w K B → ((build w).table.check = true ↔ ∃ C, Mesh K B C) :=
  correct_with ok
example {w} (a : Represents w K B) (k : HasKernel K) :
    (w.nf % 2 == 0) = true ↔ ∃ C, Mesh K B C := checkRadial_iff a k
end

#print Subdivision.Pack
#print Subdivision.Pack.Realizes
#print Subdivision.Builds
#print Subdivision.runWith
#print checkRadial
#check Subdivision.available
#print Subdivision.available
#print axioms Subdivision.available
#check Subdivision.correct_with
#print Subdivision.correct_with
#print axioms Subdivision.correct_with
#check checkRadial_iff
#print checkRadial_iff
#print axioms checkRadial_iff
#check coded_cube
#print coded_cube
#print axioms coded_cube
#check Lift.ordinary
#print Lift.ordinary
#print axioms Lift.ordinary
#check SJ.regular_size
#print SJ.regular_size
#print axioms SJ.regular_size
end PolyHex.Prescribed.Unnumbered
