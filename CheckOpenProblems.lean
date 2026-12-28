import BeltValenceExample
import ZonoUnit
import ZonoEstimate
import CubeInput
import BitMachine
import QuickHex
import CachedTimes
import SchlegelEquivalence
import TravelTimes
import OneReflex
import WarpedNecessary
import TOPP27Geometry
import BendCount
import SwitchBounds
import CubicBounds
import BallChart
import HingeChecks
import EmbeddedMesh
import CornerCharts
import SeparateSides
import BicuboidDichotomy
import QuickMachine
import BareKernel
import SevenLower
import SevenGeneral
import RayExample
import FanPlanes
import NormalConsequences
import RegularFamily
import ReducedConsequences
import LinkExample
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

section
example {F q : ℕ} (Q : Grid K F q) (e : ↥(frontier K) ≃ₜ ↥(Metric.sphere (0 : X) 1))
    (even : F % 2 = 0) :
    ∃ m : Fin F → Fin F, ∀ i, m (m i) = i ∧ i ≠ m i ∧
      ∃ j k, Q.face_edge i j = Q.face_edge (m i) k :=
  sphere_pairs Q e even
example (d : Domain K) (s : Surface K B) (k : HasKernel K) (even : B.card % 2 = 0) :
    ∃ q, ∃ Q : Grid K B.card q, Lists Q B ∧ FacePairs Q :=
  strict_kernel_pairs d s k even
example {F q : ℕ} {Q : Grid K F q} (p : Pairing.Plan Q) (D : p.Charts)
    (d : Domain K) : ∃ M : Output Q, M.H = F / 2 * 32216 :=
  Pairing.Plan.assembled D d
example (d : Domain K) (s : Surface K B) (k : HasKernel K) (even : B.card % 2 = 0) :
    ∃ C : Finset (Set X), Mesh K B C ∧ C.card = 16108 * B.card :=
  strict_kernel_count d s k even
example : ∀ K B, Domain K → Surface K B → HasKernel K → B.card % 2 = 0 →
    ∃ C : Finset (Set X), Mesh K B C ∧ C.card ≤ 16108 * B.card :=
  fun _ _ d s k e => strict_kernel_reduced_bound d s k e
example (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) (p : Bicuboid B) :
    ∃ C, Mesh K B C ∧ C.card ≤ 161080 := bicuboid_reduced_bound d s cv p
example (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) (p : WarpedBicuboid B) :
    ∃ C, Mesh K B C ∧ C.card ≤ 161080 := bicuboid_reduced_bound d s cv ⟨p.choose,p.choose_spec.1⟩
example : ∀ A, Surface CubeExample.cube A → A.card % 2 = 0 → A.card ≤ 40 →
    ∃ C : Finset (Set X), Mesh CubeExample.cube A C ∧ C.card ≤ 644320 := cube40_reduced
example (d : Domain K) (s : Surface K B) (cv : Convex ℝ K)
    (even : B.card % 2 = 0) (small : B.card ≤ 40) :
    ∃ C, Mesh K B C ∧ C.card ≤ 644320 := convex40_reduced d s cv even small
example (d : Domain K) (s : Surface K B) (k : HasKernel K) (even : B.card % 2 = 0) :
    ∃ C, Mesh K B C ∧ C.card ≤ 16108 * (B.card + reflexCount K B ^ 2) :=
  kernel_reflex_reduced d s k even
example {η : ℝ} (a : SJ.Regular η K B) :
    ∃ C, Mesh K B C ∧ C.card = 16108 * B.card ∧ ∃ r : ℝ, 0 < r ∧ SJ.Good C r :=
  regular_instance_reduced a

open Gluing.Counts Weights LocalScheme
example {W : Type} (R : Arithmetic W) :
    Solvable R pyramidColor PA ∧ Solvable R (passageColor 2) TA ∧
    Solvable R (passageColor 3) TB := ⟨solvePA R, solveTA R, solveTB R⟩
end

#print Pairing.Paired
#print Pairing.Blocks
#print Pairing.Criterion
#print Pairing.Adj
#print Pairing.cut
#print FacePairs
#print Pairing.Schedule
#print Pairing.Fan
#print Pairing.Plan
#print Pairing.Frames
#print Links.Connected
#print Links.Circuit
#print Links.Data
#print Links.Walk
#print Links.Consistent
#print LocalScheme.balance
#print LocalScheme.legal
#print LocalScheme.Solvable
#print LocalScheme.Placed
#print LocalScheme.Patch
#print LocalScheme.Separate
#print LocalScheme.Conforming
#print LocalScheme.budget
#print Pairing.Plan.group
#print Band
#print Installed
#print CubeLimit
#check Pairing.of_criterion
#print Pairing.of_criterion
#print axioms Pairing.of_criterion
#check Pairing.punctured
#print Pairing.punctured
#print axioms Pairing.punctured
#check Pairing.at_least_four
#print Pairing.at_least_four
#print axioms Pairing.at_least_four
#check Pairing.cut_nonempty
#print Pairing.cut_nonempty
#print axioms Pairing.cut_nonempty
#check Pairing.sphere_criterion
#print Pairing.sphere_criterion
#print axioms Pairing.sphere_criterion
#check sphere_pairs
#print sphere_pairs
#print axioms sphere_pairs
#check strict_kernel_pairs
#print strict_kernel_pairs
#print axioms strict_kernel_pairs
#check Pairing.schedule
#print Pairing.schedule
#print axioms Pairing.schedule
#check Pairing.plan
#print Pairing.plan
#print axioms Pairing.plan
#check Pairing.frames
#print Pairing.frames
#print axioms Pairing.frames
#check Links.omit_one
#print Links.omit_one
#print axioms Links.omit_one
#check Links.synchronized
#print Links.synchronized
#print axioms Links.synchronized
#check Links.with_pa
#print Links.with_pa
#print axioms Links.with_pa
#check Links.ring_weights
#print Links.ring_weights
#print axioms Links.ring_weights
#check LocalScheme.certify
#print LocalScheme.certify
#print axioms LocalScheme.certify
#check LocalScheme.solvePA
#print LocalScheme.solvePA
#print axioms LocalScheme.solvePA
#check LocalScheme.solveTA
#print LocalScheme.solveTA
#print axioms LocalScheme.solveTA
#check LocalScheme.solveTB
#print LocalScheme.solveTB
#print axioms LocalScheme.solveTB
#check LocalScheme.transport
#print LocalScheme.transport
#print axioms LocalScheme.transport
#check LocalScheme.instancePA
#print LocalScheme.instancePA
#print axioms LocalScheme.instancePA
#check LocalScheme.instanceTA
#print LocalScheme.instanceTA
#print axioms LocalScheme.instanceTA
#check LocalScheme.instanceTB
#print LocalScheme.instanceTB
#print axioms LocalScheme.instanceTB
#check LocalScheme.common_exchange
#print LocalScheme.common_exchange
#print axioms LocalScheme.common_exchange
#check LocalScheme.fill_total
#print LocalScheme.fill_total
#print axioms LocalScheme.fill_total
#check Pairing.Plan.charts
#print Pairing.Plan.charts
#print axioms Pairing.Plan.charts
#check Pairing.Plan.expense
#print Pairing.Plan.expense
#print axioms Pairing.Plan.expense
#check Pairing.Plan.separate
#print Pairing.Plan.separate
#print axioms Pairing.Plan.separate
#check Pairing.Plan.conforming
#print Pairing.Plan.conforming
#print axioms Pairing.Plan.conforming
#check Pairing.Plan.residual_fill
#print Pairing.Plan.residual_fill
#print axioms Pairing.Plan.residual_fill
#check Installed.close
#print Installed.close
#print axioms Installed.close
#check Pairing.Plan.installed
#print Pairing.Plan.installed
#print axioms Pairing.Plan.installed
#check Pairing.Plan.assembled
#print Pairing.Plan.assembled
#print axioms Pairing.Plan.assembled
#check strict_kernel_count
#print strict_kernel_count
#print axioms strict_kernel_count
#check strict_kernel_reduced_bound
#print strict_kernel_reduced_bound
#print axioms strict_kernel_reduced_bound
#check strict_kernel_target
#print strict_kernel_target
#print axioms strict_kernel_target
#check bicuboid_reduced_bound
#print bicuboid_reduced_bound
#print axioms bicuboid_reduced_bound
#check cube40_reduced_bound
#print cube40_reduced_bound
#print axioms cube40_reduced_bound
#check cube40_reduced
#print cube40_reduced
#print axioms cube40_reduced
#check convex40_reduced
#print convex40_reduced
#print axioms convex40_reduced
#check kernel_reflex_reduced
#print kernel_reflex_reduced
#print axioms kernel_reflex_reduced
#check kernel_joint_instance
#print kernel_joint_instance
#print axioms kernel_joint_instance
#check regular_instance_reduced
#print regular_instance_reduced
#print axioms regular_instance_reduced
#check PolyHex.TileCert.PA.indexed
#print PolyHex.TileCert.PA.indexed
#print axioms PolyHex.TileCert.PA.indexed
#check PolyHex.TileCert.PA.valid
#print PolyHex.TileCert.PA.valid
#print axioms PolyHex.TileCert.PA.valid
#check PolyHex.TileCert.PA.aligned
#print PolyHex.TileCert.PA.aligned
#print axioms PolyHex.TileCert.PA.aligned
#check PolyHex.TileCert.PA.geometric_skin
#print PolyHex.TileCert.PA.geometric_skin
#print axioms PolyHex.TileCert.PA.geometric_skin
#check PolyHex.TileCert.PA.rational
#print PolyHex.TileCert.PA.rational
#print axioms PolyHex.TileCert.PA.rational
#check PolyHex.TileCert.TA.indexed
#print PolyHex.TileCert.TA.indexed
#print axioms PolyHex.TileCert.TA.indexed
#check PolyHex.TileCert.TA.valid
#print PolyHex.TileCert.TA.valid
#print axioms PolyHex.TileCert.TA.valid
#check PolyHex.TileCert.TA.aligned
#print PolyHex.TileCert.TA.aligned
#print axioms PolyHex.TileCert.TA.aligned
#check PolyHex.TileCert.TA.geometric_skin
#print PolyHex.TileCert.TA.geometric_skin
#print axioms PolyHex.TileCert.TA.geometric_skin
#check PolyHex.TileCert.TA.rational
#print PolyHex.TileCert.TA.rational
#print axioms PolyHex.TileCert.TA.rational
#check PolyHex.TileCert.TB.indexed
#print PolyHex.TileCert.TB.indexed
#print axioms PolyHex.TileCert.TB.indexed
#check PolyHex.TileCert.TB.valid
#print PolyHex.TileCert.TB.valid
#print axioms PolyHex.TileCert.TB.valid
#check PolyHex.TileCert.TB.aligned
#print PolyHex.TileCert.TB.aligned
#print axioms PolyHex.TileCert.TB.aligned
#check PolyHex.TileCert.TB.geometric_skin
#print PolyHex.TileCert.TB.geometric_skin
#print axioms PolyHex.TileCert.TB.geometric_skin
#check PolyHex.TileCert.TB.rational
#print PolyHex.TileCert.TB.rational
#print axioms PolyHex.TileCert.TB.rational
section
example : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ r : ℝ, 0 < r ∧ ∃ b : ℕ, ∀ K B,
    (Domain K ∧ Surface K B ∧ Convex ℝ K ∧ B.card % 2 = 0 ∧ ∃ D : ℝ,
      0 < D ∧ SJ.Diameter K D ∧ ∃ o ∈ interior K, ∀ f ∈ B, ∀ j : Fin 4,
        η * D^3 ≤ |SJ.det (f j - o) (f (j+1) - o) (f (j+2) - o)|) →
    ∃ C, Mesh K B C ∧ C.card ≤ b * B.card ∧
      ∀ A ∈ C, ∃ c : HexCell, c.body = A ∧ SJ.Oriented c.corner ∧
        ∀ u ∈ CubeExample.cube, r ≤ SJ.scaled c.corner u := regular_family_quality
example : ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧ ∀ K B, SJ.Regular η K B →
    ∃ C, Mesh K B C ∧ C.card = 16108 * B.card ∧ SJ.Good C r := regular_count_quality
end
#print SJ.Diameter
#print SJ.Shapes
#print SJ.Controlled
#print SJ.ChartFamily
#print SJ.ChartFamily.Contains
#print SJ.Volume.admissible
#print SJ.Volume.constraints
#print SJ.Volume.Separated
#print Pairing.Normalized
#print Pairing.Plan.Conditioned
#check SJ.Shapes.bound
#print SJ.Shapes.bound
#print axioms SJ.Shapes.bound
#check SJ.Volume.bounds
#print SJ.Volume.bounds
#print axioms SJ.Volume.bounds
#check SJ.Volume.centers
#print SJ.Volume.centers
#print axioms SJ.Volume.centers
#check SJ.Volume.controlled_children
#print SJ.Volume.controlled_children
#print axioms SJ.Volume.controlled_children
#check Pairing.normalized_fan
#print Pairing.normalized_fan
#print axioms Pairing.normalized_fan
#check Pairing.Initial.plans
#print Pairing.Initial.plans
#print axioms Pairing.Initial.plans
#check Pairing.Initial.charts
#print Pairing.Initial.charts
#print axioms Pairing.Initial.charts
#check Pairing.Plan.uniform_on_frames
#print Pairing.Plan.uniform_on_frames
#print axioms Pairing.Plan.uniform_on_frames
#check regular_normal_forms
#print regular_normal_forms
#print axioms regular_normal_forms
#check regular_count_quality
#print regular_count_quality
#print axioms regular_count_quality
#check regular_family_quality
#print regular_family_quality
#print axioms regular_family_quality
section
example : ∀ w : HexInput, ∀ K B, Represents w K B →
    (decideHex w = true ↔ ∃ C : Finset (Set X), Mesh K B C) := decide_hex_correct
example : ∀ w : HexInput, ∀ K B, Domain K → Surface K B →
    Function.Injective w.xyz → Function.Injective w.loop →
    (∀ v, v ∈ B ↔ ∃ i, w.loop i = v) → (∀ a, ∃ i j, w.face i j = a) →
    (decideHex w = true ↔ ∃ C, Mesh K B C) :=
  fun w K B d s a b l v => decides w K B ⟨d,s,a,b,l,v⟩
example : ∃ B, Represents UnitTest.unitInput CubeExample.cube B := UnitTest.legal
example : decideHex UnitTest.unitInput = true := UnitTest.cube_accepted
example (w : HexInput) : RatGeom.size w ≤ w.nv + (8*w.nf)^3 := RatGeom.size_bound w
end
#print Sampling.Sound
#print Sampling.Bits
#print Sampling.Gate
#print RatGeom.Names
#print RatGeom.candidates
#print RatGeom.aim
#print RatGeom.encounters
#print RatGeom.inside
#print RatGeom.accepts
#print RatGeom.inventory
#print RatGeom.raw
#print RatGeom.run
#print decideHex
#print UnitTest.unitInput
#check Sampling.criterion
#print Sampling.criterion
#print axioms Sampling.criterion
#check Sampling.sampled
#print Sampling.sampled
#print axioms Sampling.sampled
#check Sampling.finite_test
#print Sampling.finite_test
#print axioms Sampling.finite_test
#check RatGeom.Names.inside_iff
#print RatGeom.Names.inside_iff
#print axioms RatGeom.Names.inside_iff
#check RatGeom.Names.accepts_iff
#print RatGeom.Names.accepts_iff
#print axioms RatGeom.Names.accepts_iff
#check RatGeom.candidate_count
#print RatGeom.candidate_count
#print axioms RatGeom.candidate_count
#check RatGeom.size_bound
#print RatGeom.size_bound
#print axioms RatGeom.size_bound
#check RatGeom.Names.sampled
#print RatGeom.Names.sampled
#print axioms RatGeom.Names.sampled
#check RatGeom.run_correct
#print RatGeom.run_correct
#print axioms RatGeom.run_correct
#check decide_hex_correct
#print decide_hex_correct
#print axioms decide_hex_correct
#check decides
#print decides
#print axioms decides
#check UnitTest.legal
#print UnitTest.legal
#print axioms UnitTest.legal
#check UnitTest.cube_accepted
#print UnitTest.cube_accepted
#print axioms UnitTest.cube_accepted
section
example (w : HexInput) (s : List Bool) :
    Wire.parser (Wire.encode w ++ s) = ⟨w,s,(Wire.encode w).length⟩ :=
  Wire.roundtrip w s
example (w : HexInput) : w.nv ≤ bitLength w ∧ w.nf ≤ bitLength w := ⟨Wire.nv w,Wire.nf w⟩
example (w : HexInput) (q : ℚ) (r : RatGeom.Register w q) :
    q.num.natAbs.size ≤ RatGeom.width (bitLength w) ∧ q.den.size ≤ RatGeom.width (bitLength w) :=
  r.sizes
example (w : HexInput) :
    (CPU.execute (Wire.encode w)).out = decideHex w ∧
    (CPU.execute (Wire.encode w)).ticks ≤ CPU.clock (bitLength w) :=
  ⟨(CPU.executed w).1,CPU.timing w⟩
example (w : HexInput) : cost w =
    (CPU.execute (Wire.encode w)).ticks * CPU.wordBits (bitLength w) * CPU.wordBits (bitLength w) := by
  rw [mul_assoc]
  rfl
example (w : HexInput) (K B) (h : Represents w K B) :
    (CPU.bitRun (Wire.encode w)).out = true ↔ ∃ C : Finset (Set X), Mesh K B C :=
  encoded_hex_correct w K B h
example : ∃ a k : ℕ, ∀ w : HexInput, (∃ K B, Represents w K B) →
    (CPU.bitRun (Wire.encode w)).ticks ≤ a * (1 + (Wire.encode w).length)^k :=
  decide_hex_polytime
example : ∃ a k : ℕ, ∀ w : HexInput, cost w ≤ a*(1+bitLength w)^k := all_encoded_cost
end
#print Wire.encode
#print Wire.parser
#print bitLength
#print RatGeom.Fits
#print RatGeom.Query
#print RatGeom.Register
#print CPU.Bill
#print CPU.eliminate
#print CPU.verify
#print CPU.inWork
#print CPU.samples
#print CPU.gateWork
#print CPU.assembly
#print CPU.machine
#print CPU.execute
#print CPU.clock
#print CPU.wordBits
#print CPU.tariff
#print CPU.bitRun
#print cost
#check Wire.roundtrip
#print Wire.roundtrip
#print axioms Wire.roundtrip
#check Wire.injective
#print Wire.injective
#print axioms Wire.injective
#check Wire.digits
#print Wire.digits
#print axioms Wire.digits
#check RatGeom.Register.sizes
#print RatGeom.Register.sizes
#print axioms RatGeom.Register.sizes
#check RatGeom.Register.comparison
#print RatGeom.Register.comparison
#print axioms RatGeom.Register.comparison
#check CPU.generated
#print CPU.generated
#print axioms CPU.generated
#check CPU.aim_value
#print CPU.aim_value
#print axioms CPU.aim_value
#check CPU.crossing_spec
#print CPU.crossing_spec
#print axioms CPU.crossing_spec
#check CPU.in_cost
#print CPU.in_cost
#print axioms CPU.in_cost
#check CPU.samples_spec
#print CPU.samples_spec
#print axioms CPU.samples_spec
#check CPU.gate_cost
#print CPU.gate_cost
#print axioms CPU.gate_cost
#check CPU.eliminated
#print CPU.eliminated
#print axioms CPU.eliminated
#check CPU.verify_ok
#print CPU.verify_ok
#print axioms CPU.verify_ok
#check CPU.checked_spec
#print CPU.checked_spec
#print axioms CPU.checked_spec
#check CPU.Dense.system_value
#print CPU.Dense.system_value
#print axioms CPU.Dense.system_value
#check CPU.Dense.system_cost
#print CPU.Dense.system_cost
#print axioms CPU.Dense.system_cost
#check CPU.executed
#print CPU.executed
#print axioms CPU.executed
#check CPU.timing
#print CPU.timing
#print axioms CPU.timing
#check CPU.word_capacity
#print CPU.word_capacity
#print axioms CPU.word_capacity
#check CPU.bitRun_value
#print CPU.bitRun_value
#print axioms CPU.bitRun_value
#check encoded_hex_correct
#print encoded_hex_correct
#print axioms encoded_hex_correct
#check all_encoded_cost
#print all_encoded_cost
#print axioms all_encoded_cost
#check decide_hex_polytime
#print decide_hex_polytime
#print axioms decide_hex_polytime
section
example : ∀ w K B, Represents w K B → (quickHex w = true ↔ ∃ C, Mesh K B C) :=
  quick_correct
example : quickHex UnitTest.unitInput = true := quick_cube
end
#print RatGeom.supports
#print quickHex
#check RatGeom.Names.convex
#print RatGeom.Names.convex
#print axioms RatGeom.Names.convex
#check quick_correct
#print quick_correct
#print axioms quick_correct
#check quick_agrees
#print quick_agrees
#print axioms quick_agrees
#check quick_cube
#print quick_cube
#print axioms quick_cube
section
open Lift
example : ∀ P B, Admissible P B →
    ((∃ C h, Mesh P B C ∧ RegularLift P C h) ↔ ∃ Q, Almost P Q) :=
  fun _ _ a => schlegel_iff a
example : (∀ P B, Admissible P B → ∃ C h, Mesh P B C ∧ RegularLift P C h) ↔
    (∀ P B, Admissible P B → ∃ Q, Almost P Q) := targets_iff
example : ∀ w x, RatGeom.fastInside w x = RatGeom.inside w x :=
  RatGeom.fastInside_eq
end
#print Lift.View.Plane
#print Lift.View.Diagram
#print Lift.View.Plane.project
#print Lift.View.Sight.region
#print Lift.View.Sight.cells
#print RatGeom.screen
#print RatGeom.fastInside
#check RatGeom.fastAim_eq
#print RatGeom.fastAim_eq
#print axioms RatGeom.fastAim_eq
#check RatGeom.fastInside_eq
#print RatGeom.fastInside_eq
#print axioms RatGeom.fastInside_eq
#check Lift.View.supporting
#print Lift.View.supporting
#print axioms Lift.View.supporting
#check Lift.View.intersection
#print Lift.View.intersection
#print axioms Lift.View.intersection
#check Lift.View.Diagram.eye
#print Lift.View.Diagram.eye
#print axioms Lift.View.Diagram.eye
#check Lift.View.Plane.preserves
#print Lift.View.Plane.preserves
#print axioms Lift.View.Plane.preserves
#check Lift.View.Straight.iso
#print Lift.View.Straight.iso
#print axioms Lift.View.Straight.iso
#check Lift.View.Sight.cube
#print Lift.View.Sight.cube
#print axioms Lift.View.Sight.cube
#check Lift.View.Sight.prescribed
#print Lift.View.Sight.prescribed
#print axioms Lift.View.Sight.prescribed
#check Lift.View.Sight.mesh
#print Lift.View.Sight.mesh
#print axioms Lift.View.Sight.mesh
#check Lift.View.Sight.certificate
#print Lift.View.Sight.certificate
#print axioms Lift.View.Sight.certificate
#check Lift.from_almost
#print Lift.from_almost
#print axioms Lift.from_almost
#check Lift.schlegel_iff
#print Lift.schlegel_iff
#print axioms Lift.schlegel_iff
#check Lift.three_of_four
#print Lift.three_of_four
#print axioms Lift.three_of_four
#check Lift.targets_iff
#print Lift.targets_iff
#print axioms Lift.targets_iff
example : ∀ w x, RatGeom.cachedInside w x = RatGeom.inside w x := RatGeom.cachedInside_eq
#print RatGeom.times
#print RatGeom.cachedInside
#check RatGeom.skin_at
#print RatGeom.skin_at
#print axioms RatGeom.skin_at
#check RatGeom.count_at
#print RatGeom.count_at
#print axioms RatGeom.count_at
#check RatGeom.cachedInside_eq
#print RatGeom.cachedInside_eq
#print axioms RatGeom.cachedInside_eq
section
example : ∀ K B, Domain K → Surface K B → (reflexCount K B = 0 ↔ Convex ℝ K) :=
  fun _ _ d s => reflex_zero_iff_convex d s
example : ∀ K B, Domain K → Surface K B → reflexCount K B ≤ 1 →
    ∀ δ : Tuple → Bool, ∃ T, Triangulation K B δ T ∧ T.card = 2 * B.card :=
  fun _ _ d s => one_reflex_tets d s
example : ∀ K B, Domain K → Surface K B → reflexCount K B ≤ 1 → B.card % 2 = 0 →
    ∃ C, Mesh K B C ∧ C.card = 16108 * B.card :=
  fun _ _ d s => one_reflex_hex d s
end
#print Unbent.Patch
#print Unbent.Local
#print Unbent.blocked
#print Unbent.Seats
#print Unbent.Clear
#check Unbent.drift
#print Unbent.drift
#print axioms Unbent.drift
#check Unbent.slide
#print Unbent.slide
#print axioms Unbent.slide
#check Unbent.finite_bad
#print Unbent.finite_bad
#print axioms Unbent.finite_bad
#check Unbent.chord
#print Unbent.chord
#print axioms Unbent.chord
#check Unbent.from_anchor
#print Unbent.from_anchor
#print axioms Unbent.from_anchor
#check Unbent.convex_of_finite
#print Unbent.convex_of_finite
#print axioms Unbent.convex_of_finite
#check reflex_zero_iff_convex
#print reflex_zero_iff_convex
#print axioms reflex_zero_iff_convex
#check zero_reflex_tets
#print zero_reflex_tets
#print axioms zero_reflex_tets
#check zero_reflex_hex
#print zero_reflex_hex
#print axioms zero_reflex_hex
#check Unbent.unblocked
#print Unbent.unblocked
#print axioms Unbent.unblocked
#check Unbent.locate
#print Unbent.locate
#print axioms Unbent.locate
#check Unbent.kernel_of_clear
#print Unbent.kernel_of_clear
#print axioms Unbent.kernel_of_clear
#check one_reflex_kernel
#print one_reflex_kernel
#print axioms one_reflex_kernel
#check one_reflex_tets
#print one_reflex_tets
#print axioms one_reflex_tets
#check one_reflex_hex
#print one_reflex_hex
#print axioms one_reflex_hex
section
open Lift
example : Admissible Warp.solid Warp.skin := warped_admissible
example : ∀ P B C h, Admissible P B → Mesh P B C → RegularLift P C h → 6 < B.card →
    B.card ≤ C.card := fun _ _ _ _ a m r => many_cells a m r
example : ∀ C h, Mesh Warp.solid Warp.skin C → RegularLift Warp.solid C h →
    Negative Warp.solid h ∧ 10 ≤ C.card ∧
    ∀ A ∈ C, ∃ x ∈ A.extremePoints ℝ, x ∈ interior Warp.solid :=
  fun _ _ m r => warped_count m r
example : ∀ Q, Almost Warp.solid Q →
    10 ≤ Nat.card {S : Set Y // Facet4 Q S ∧ S ≠ top Warp.solid} := fun _ q => warped_sides q
end
#check Lift.true_facets_of_extreme
#print Lift.true_facets_of_extreme
#print axioms Lift.true_facets_of_extreme
#check Lift.warped_admissible
#print Lift.warped_admissible
#print axioms Lift.warped_admissible
#check Lift.negative_many
#print Lift.negative_many
#print axioms Lift.negative_many
#check Lift.one_panel
#print Lift.one_panel
#print axioms Lift.one_panel
#check Lift.many_cells
#print Lift.many_cells
#print axioms Lift.many_cells
#check Lift.new_corner
#print Lift.new_corner
#print axioms Lift.new_corner
#check Lift.many_sides
#print Lift.many_sides
#print axioms Lift.many_sides
#check Lift.warped_count
#print Lift.warped_count
#print axioms Lift.warped_count
#check Lift.warped_sides
#print Lift.warped_sides
#print axioms Lift.warped_sides
#check Lift.no_lift_without_inner_corner
#print Lift.no_lift_without_inner_corner
#print axioms Lift.no_lift_without_inner_corner
section
example : ∀ K B, Domain K → Surface K B → SimplyConnectedSpace (↥K) →
    ((∃ C : Finset (Set X), Mesh K B C) ↔ B.card % 2 = 0) :=
  fun _ _ d s sc => topp27 d s sc
end
#check alternates_of_simply_connected
#print alternates_of_simply_connected
#print axioms alternates_of_simply_connected
#check all_boundary_cycles_even
#print all_boundary_cycles_even
#print axioms all_boundary_cycles_even
#check boundary_parity_of_simply_connected
#print boundary_parity_of_simply_connected
#print axioms boundary_parity_of_simply_connected
#check cycles_iff_even_of_simply_connected
#print cycles_iff_even_of_simply_connected
#print axioms cycles_iff_even_of_simply_connected
#check topp27
#print topp27
#print axioms topp27
#check topp27_sufficiency
#print topp27_sufficiency
#print axioms topp27_sufficiency
#check topp27_simultaneous
#print topp27_simultaneous
#print axioms topp27_simultaneous
#check topp27_explicit_geometry
#print topp27_explicit_geometry
#print axioms topp27_explicit_geometry
section
example :
    ∃ K B, Domain K ∧ Surface K B ∧ PL.Ball K ∧ PL.Sphere B ∧ PL.Extension B ∧
      RationalSurface B ∧ Bicuboid B ∧ B.card = 10 ∧ ¬ Convex ℝ K ∧ reflexCount K B = 1 ∧
      (∀ δ, ∃ T, Triangulation K B δ T ∧ T.card = 20) ∧
      ∃ C, Mesh K B C ∧ C.card = 161080 := Bend.realized
end

#print Bend.solid
#print Bend.fold
#print Bend.panels
#print Bend.ridge
#check Bend.domain
#print Bend.domain
#print axioms Bend.domain
#check Bend.surface
#print Bend.surface
#print axioms Bend.surface
#check Bend.ball
#print Bend.ball
#print axioms Bend.ball
#check Bend.sphere
#print Bend.sphere
#print axioms Bend.sphere
#check Bend.extension
#print Bend.extension
#print axioms Bend.extension
#check Bend.nonconvex
#print Bend.nonconvex
#print axioms Bend.nonconvex
#check Bend.unique
#print Bend.unique
#print axioms Bend.unique
#check Bend.count
#print Bend.count
#print axioms Bend.count
#check Bend.realized
#print Bend.realized
#print axioms Bend.realized
section
variable {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
example (t : Refined Q diag T) (d : Domain K) (h : t.Extra.Nonempty) :
    ∃ U, ∃ s : Refined Q diag U, s.Extra.ncard < t.Extra.ncard ∧
      (t.Rational → s.Rational) ∧ U ≤ T + 4096 :=
  Sweep.step t d h

example (t : Refined Q diag T) (d : Domain K) :
    ∃ U, ∃ r : Compatible Q diag U, (t.Rational → r.Rational) ∧
      U ≤ T + 4096 * t.Extra.ncard := Sweep.finish t d

example (t : Refined Q diag T) (d : Domain K) :
    ∃ U, ∃ r : Compatible Q diag U, (t.Rational → r.Rational) ∧ U ≤ 16385 * T :=
  Sweep.linear t d

example (d : Domain K) (l : Lists Q B) (t : Refined Q diag T) :
    ∃ δ R, Triangulation K B δ R ∧ R.card ≤ 16385 * T ∧ ∀ i, δ (Q.quad i).v = diag i :=
  cleanup_tets d l t

example (d : Domain K) (l : Lists Q B) (p : Cycles K B) (t : Refined Q diag T) :
    ∃ C, Mesh K B C ∧ C.card ≤ (385568 * 16385) * T ∧
      (RationalSurface B → RationalMesh C) := cleanup_mesh d l p t

example :
    (∃ a : ℕ, 0 < a ∧ ∀ K B, Domain K → Surface K B →
      ∃ δ T, Triangulation K B δ T ∧ T.card ≤ a * (B.card + reflexCount K B ^ 2)) ↔
    (∃ a : ℕ, 0 < a ∧ ∀ K B, Domain K → Surface K B →
      ∃ q, ∃ Q : Grid K B.card q, Lists Q B ∧
        ∃ (diag : Fin B.card → Bool) (T : ℕ), Nonempty (Refined Q diag T) ∧
          T ≤ a * (B.card + reflexCount K B ^ 2)) := reflex_refinement_iff
end

#print Refined
#print Refined.Extra
#print RefinedBudget
#print Sweep.Chart
#print Sweep.arcs
#print Sweep.mates
#check Sweep.height
#print Sweep.height
#print axioms Sweep.height
#check Sweep.coordinates
#print Sweep.coordinates
#print axioms Sweep.coordinates
#check Sweep.third
#print Sweep.third
#print axioms Sweep.third
#check Sweep.planar_budget
#print Sweep.planar_budget
#print axioms Sweep.planar_budget
#check Sweep.few_mates
#print Sweep.few_mates
#print axioms Sweep.few_mates
#check Sweep.shell_cost
#print Sweep.shell_cost
#print axioms Sweep.shell_cost
#check Sweep.remove_one
#print Sweep.remove_one
#print axioms Sweep.remove_one
#check Sweep.step
#print Sweep.step
#print axioms Sweep.step
#check Sweep.finish
#print Sweep.finish
#print axioms Sweep.finish
#check Sweep.linear
#print Sweep.linear
#print axioms Sweep.linear
#check Sweep.first
#print Sweep.first
#print axioms Sweep.first
#check cleanup_tets
#print cleanup_tets
#print axioms cleanup_tets
#check cleanup_mesh
#print cleanup_mesh
#print axioms cleanup_mesh
#check reflex_refinement_iff
#print reflex_refinement_iff
#print axioms reflex_refinement_iff
#check reflex_hex_of_refinement
#print reflex_hex_of_refinement
#print axioms reflex_hex_of_refinement
section
variable {F q N : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

example (d : Domain K) (Q : Grid K F q) (diag : Fin F → Bool) :
    ∃ T, ∃ t : Refined Q diag T, (Q.Rational → t.Rational) ∧ T ≤ 4096 * F^3 :=
  OrderedCut.initial_bound d Q diag

example (d : Domain K) (Q : Grid K F q) (diag : Fin F → Bool) :
    ∃ U, ∃ r : Compatible Q diag U, (Q.Rational → r.Rational) ∧
      U ≤ (16385 * 4096) * F^3 := cubic_compatible d Q diag

example (d : Domain K) (s : Surface K B) (δ : Tuple → Bool) :
    ∃ R, Triangulation K B δ R ∧ R.card ≤ (16385 * 4096) * B.card^3 :=
  cubic_tets d s δ

example (d : Domain K) (s : Surface K B) (p : Cycles K B) :
    ∃ C, Mesh K B C ∧ C.card ≤ (385568 * (16385 * 4096)) * B.card^3 ∧
      (RationalSurface B → RationalMesh C) :=
  cubic_hex d s p

example (d : Domain K) (t : Compatible Q diag N) (δ : Fin F → Bool) :
    ∃ U, ∃ r : Compatible Q δ U, (Q.Rational → t.Rational → r.Rational) ∧
      U ≤ 8*N+2*F ∧ U ≤ 12*N := compatible_switch d t δ

example (d : Domain K) (s : Surface K B) {α : Tuple → Bool} {R : Finset Tuple}
    (t : Triangulation K B α R) (δ : Tuple → Bool) :
    ∃ V, Triangulation K B δ V ∧ V.card ≤ 8*R.card+2*B.card ∧ V.card ≤ 12*R.card :=
  change_diagonals d s t δ

example :
    (∃ a : ℕ, 0 < a ∧ ∀ K B, Domain K → Surface K B →
      ∃ δ T, Triangulation K B δ T ∧ T.card ≤ a * (B.card + reflexCount K B ^ 2)) ↔
    (∃ a : ℕ, 0 < a ∧ ∀ K B, Domain K → Surface K B →
      ∀ δ, ∃ T, Triangulation K B δ T ∧ T.card ≤ a * (B.card + reflexCount K B ^ 2)) :=
  prescribed_iff
end

#print OrderedCut.Triangular
#print OrderedCut.Code
#print OrderedCut.code
#print Switch.verts
#check OrderedCut.triangular_coeff
#print OrderedCut.triangular_coeff
#print axioms OrderedCut.triangular_coeff
#check OrderedCut.overlap
#print OrderedCut.overlap
#print axioms OrderedCut.overlap
#check OrderedCut.wall
#print OrderedCut.wall
#print axioms OrderedCut.wall
#check OrderedCut.distinguish
#print OrderedCut.distinguish
#print axioms OrderedCut.distinguish
#check OrderedCut.count
#print OrderedCut.count
#print axioms OrderedCut.count
#check OrderedCut.initial_bound
#print OrderedCut.initial_bound
#print axioms OrderedCut.initial_bound
#check cubic_compatible
#print cubic_compatible
#print axioms cubic_compatible
#check cubic_tets
#print cubic_tets
#print axioms cubic_tets
#check cubic_hex
#print cubic_hex
#print axioms cubic_hex
#check Switch.shared
#print Switch.shared
#print axioms Switch.shared
#check Switch.contact
#print Switch.contact
#print axioms Switch.contact
#check Switch.rebuild
#print Switch.rebuild
#print axioms Switch.rebuild
#check compatible_switch
#print compatible_switch
#print axioms compatible_switch
#check change_diagonals
#print change_diagonals
#print axioms change_diagonals
#check prescribed_iff
#print prescribed_iff
#print axioms prescribed_iff
section
open scoped Classical in
example (s : PL.Sphere B) :
    ∃ q, ∃ Q : Grid (PL.carrier B) B.card q, Lists Q B ∧
      ∀ T : Finset (Set X), (∀ u ∈ T, Edge B u) → Unordered.EvenDegrees T →
        ∃ faces : Fin B.card → Bool, ∀ j, Parity.dot (faceIncidence Q j) faces =
          decide (Q.edgePair j ∈ T) := s.rims

example (s : PL.Sphere B) : ∃ c, EdgeColor B c := s.color

example (s : PL.Sphere B) (d : Domain K) (h : frontier K = PL.carrier B) :
    Surface K B ∧ ((∃ C, Mesh K B C) ↔ B.card % 2 = 0) := s.for_region d h

example (h : PL.PLIso CubeExample.cube K) : Domain K := PL.Ball.domain h

example (d : Domain K) (f : X → X) (p : PL.FiniteAffine K f) (cf : ContinuousOn f K)
    (j : InjOn f K) : f '' frontier K = frontier (f '' K) :=
  PL.LocalImage.injection_frontier d p cf j

example (d : Domain K) (f : X → X) (p : PL.FiniteAffine K f) (cf : ContinuousOn f K)
    (j : InjOn f K) : PL.PLIso K (f '' K) :=
  PL.LocalImage.from_injection d p cf j

example (s : PL.Sphere B) (even : B.card % 2 = 0) :
    (∃ K, Domain K ∧ Surface K B ∧ PL.Ball K ∧ ∃ C, Mesh K B C) ↔
    ∃ f : X → X, ContinuousOn f CubeExample.cube ∧ InjOn f CubeExample.cube ∧
      PL.FiniteAffine CubeExample.cube f ∧ f '' frontier CubeExample.cube = PL.carrier B :=
  PL.sphere_chart_iff s even

example :
    (∀ B, PL.Sphere B → B.card % 2 = 0 →
      ∃ K, Domain K ∧ Surface K B ∧ PL.Ball K ∧ ∃ C, Mesh K B C) ↔
    (∀ B, PL.Sphere B → B.card % 2 = 0 → ∃ f : X → X,
      ContinuousOn f CubeExample.cube ∧ InjOn f CubeExample.cube ∧
      PL.FiniteAffine CubeExample.cube f ∧ f '' frontier CubeExample.cube = PL.carrier B) :=
  PL.chart_target_iff
end

#print PL.BoundByCube
#check PL.compact_exact
#print PL.compact_exact
#print axioms PL.compact_exact
#check PL.Sphere.rims
#print PL.Sphere.rims
#print axioms PL.Sphere.rims
#check PL.Sphere.color
#print PL.Sphere.color
#print axioms PL.Sphere.color
#check PL.Sphere.for_region
#print PL.Sphere.for_region
#print axioms PL.Sphere.for_region
#check PL.PLIso.domain
#print PL.PLIso.domain
#print axioms PL.PLIso.domain
#check PL.Ball.domain
#print PL.Ball.domain
#print axioms PL.Ball.domain
#check PL.embedded_iff
#print PL.embedded_iff
#print axioms PL.embedded_iff
#check PL.LocalImage.squeeze
#print PL.LocalImage.squeeze
#print axioms PL.LocalImage.squeeze
#check PL.LocalImage.into_interior
#print PL.LocalImage.into_interior
#print axioms PL.LocalImage.into_interior
#check PL.LocalImage.reverse_pieces
#print PL.LocalImage.reverse_pieces
#print axioms PL.LocalImage.reverse_pieces
#check PL.LocalImage.from_injection
#print PL.LocalImage.from_injection
#print axioms PL.LocalImage.from_injection
#check PL.LocalImage.injection_frontier
#print PL.LocalImage.injection_frontier
#print axioms PL.LocalImage.injection_frontier
#check PL.cube_chart_iff
#print PL.cube_chart_iff
#print axioms PL.cube_chart_iff
#check PL.sphere_chart_iff
#print PL.sphere_chart_iff
#print axioms PL.sphere_chart_iff
#check PL.chart_target_iff
#print PL.chart_target_iff
#print axioms PL.chart_target_iff
#check PL.chart_example
#print PL.chart_example
#print axioms PL.chart_example

section
variable {C : Finset (Set X)}
example (m : Mesh K B C) (cv : Convex ℝ K) (c : Lift.Coefficients C) :
    Lift.FacetSystem B c ↔ Lift.VertexSystem B c := Lift.facet_iff_vertex m cv c

example (m : Mesh K B C) (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) :
    (∃ h, Lift.RegularLift K C h) ↔ ∃ c : Lift.Coefficients C, Lift.FacetSystem B c :=
  Lift.facet_iff_lift m d s cv

example (m : Mesh K B C) (cv : Convex ℝ K) (g : Lift.Across.Geometry B C)
    (c : Lift.Coefficients C) :
    (∀ i, Lift.Across.Test g c i) ↔ Lift.VertexSystem B c := Lift.Across.test_iff m cv g c

example (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) (m : Mesh K B C) :
    ∃ g : Lift.Across.Geometry B C, Nat.card (Lift.Across.Row B C) ≤ 96*C.card + 4*B.card ∧
      ((∃ h, Lift.RegularLift K C h) ↔ ∃ c : Lift.Coefficients C, ∀ i, Lift.Across.Test g c i) :=
  Lift.Across.sparse d s cv m
end
#print Lift.FacetSystem
#print Lift.Across.Geometry
#print Lift.Across.Joint
#print Lift.Across.Row
#print Lift.Across.Test
#check Lift.Across.neighbor
#print Lift.Across.neighbor
#print axioms Lift.Across.neighbor
#check Lift.FacetSystem.ascent
#print Lift.FacetSystem.ascent
#print axioms Lift.FacetSystem.ascent
#check Lift.FacetSystem.maximum_mem
#print Lift.FacetSystem.maximum_mem
#print axioms Lift.FacetSystem.maximum_mem
#check Lift.FacetSystem.global_system
#print Lift.FacetSystem.global_system
#print axioms Lift.FacetSystem.global_system
#check Lift.facet_iff_vertex
#print Lift.facet_iff_vertex
#print axioms Lift.facet_iff_vertex
#check Lift.facet_iff_lift
#print Lift.facet_iff_lift
#print axioms Lift.facet_iff_lift
#check Lift.warped_facets
#print Lift.warped_facets
#print axioms Lift.warped_facets
#check Lift.Across.bound
#print Lift.Across.bound
#print axioms Lift.Across.bound
#check Lift.Across.rows
#print Lift.Across.rows
#print axioms Lift.Across.rows
#check Lift.Across.test_iff
#print Lift.Across.test_iff
#print axioms Lift.Across.test_iff
#check Lift.Across.sparse
#print Lift.Across.sparse
#print axioms Lift.Across.sparse

section
variable {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
#print PL.ClosedBody
#print PL.enclosed
#print PL.Puncturable
#print PL.Winding.Apex
#print PL.Winding.Apex.oddPart
#print PL.Winding.Apex.region
#print PL.RouteData
example (s : PL.Sphere B) :
    ∃! K, IsCompact K ∧ closure (interior K) = K ∧ frontier K = PL.carrier B :=
  PL.Sphere.enclosure s
example (s : PL.Sphere B) (c : IsCompact K) (r : closure (interior K) = K)
    (e : frontier K = PL.carrier B) : PL.enclosed B = K := s.enclosed_eq c r e
example (s : PL.Sphere B) : (∃ K, Domain K ∧ Surface K B) ↔ Manifold (PL.enclosed B) :=
  s.manifold_iff
example (s : PL.Sphere B) : PL.Puncturable (PL.enclosed B) ∧ Surface (PL.enclosed B) B :=
  s.puncturable
example : PL.EmbeddedTarget ↔ ∀ B, PL.Sphere B → B.card % 2 = 0 → PL.Ball (PL.enclosed B) :=
  PL.embedded_ball_iff
example (d : PL.Puncturable K) (G : Grid K F q) (δ : Fin F → Bool) :
    ∃ n, ∃ t : Compatible G δ n, (G.Rational → t.Rational) ∧
      n ≤ (16385 * 4096) * F^3 := d.compare G δ
example (d : PL.Puncturable K) (h : Conditions Q) (t : Compatible Q diag T) :
    ∃ M : Output Q, M.H ≤ 385568 * T ∧ (Q.Rational → M.Rational) :=
  d.construct h t
example (d : PL.Puncturable K) (s : Surface K B) : (∃ C, Mesh K B C) ↔ Cycles K B :=
  d.mesh_iff s
example (s : PL.Sphere B) :
    (∃ C, Mesh (PL.enclosed B) B C) ↔ B.card % 2 = 0 := s.enclosed_mesh_iff
example (s : PL.Sphere B) (even : B.card % 2 = 0) :
    ∃ C, Mesh (PL.enclosed B) B C ∧ C.card ≤ (385568 * (16385 * 4096)) * B.card^3 ∧
      (RationalSurface B → RationalMesh C) := s.enclosed_mesh even
example (s : PL.Sphere B) (even : B.card % 2 = 0) :
    ∃ K, IsCompact K ∧ IsConnected K ∧ closure (interior K) = K ∧
      (∀ T : Set X, T.Finite → IsPreconnected (K \ T)) ∧ Surface K B ∧
      ∃ C, Mesh K B C ∧ C.card ≤ (385568 * (16385 * 4096)) * B.card^3 ∧
        (RationalSurface B → RationalMesh C) := PL.sphere_mesh_from_boundary s even
example :
    ∃ B, PL.Sphere B ∧ B.card = 6 ∧ PL.Puncturable (PL.enclosed B) ∧
      PL.Ball (PL.enclosed B) ∧ ∃ C, Mesh (PL.enclosed B) B C := PL.embedded_example
end
#check PL.Winding.planes
#print PL.Winding.planes
#print axioms PL.Winding.planes
#check PL.Winding.generic_point
#print PL.Winding.generic_point
#print axioms PL.Winding.generic_point
#check PL.Winding.sides_cancel
#print PL.Winding.sides_cancel
#print axioms PL.Winding.sides_cancel
#check PL.Winding.Planes.jump
#print PL.Winding.Planes.jump
#print axioms PL.Winding.Planes.jump
#check PL.Winding.Planes.exact_skin
#print PL.Winding.Planes.exact_skin
#print axioms PL.Winding.Planes.exact_skin
#check PL.Winding.pass_to_solid
#print PL.Winding.pass_to_solid
#print axioms PL.Winding.pass_to_solid
#check PL.Winding.equal_regions
#print PL.Winding.equal_regions
#print axioms PL.Winding.equal_regions
#check PL.Sphere.enclosure
#print PL.Sphere.enclosure
#print axioms PL.Sphere.enclosure
#check PL.Sphere.enclosed_eq
#print PL.Sphere.enclosed_eq
#print axioms PL.Sphere.enclosed_eq
#check PL.Sphere.puncturable
#print PL.Sphere.puncturable
#print axioms PL.Sphere.puncturable
#check PL.Sphere.manifold_iff
#print PL.Sphere.manifold_iff
#print axioms PL.Sphere.manifold_iff
#check PL.Sphere.ball_iff
#print PL.Sphere.ball_iff
#print axioms PL.Sphere.ball_iff
#check PL.embedded_ball_iff
#print PL.embedded_ball_iff
#print axioms PL.embedded_ball_iff
#check PL.Puncturable.separator
#print PL.Puncturable.separator
#print axioms PL.Puncturable.separator
#check PL.WeakProof.cubic_compatible
#print PL.WeakProof.cubic_compatible
#print axioms PL.WeakProof.cubic_compatible
#check PL.WeakProof.construct_joint
#print PL.WeakProof.construct_joint
#print axioms PL.WeakProof.construct_joint
#check PL.Puncturable.compare
#print PL.Puncturable.compare
#print axioms PL.Puncturable.compare
#check PL.Puncturable.construct
#print PL.Puncturable.construct
#print axioms PL.Puncturable.construct
#check PL.necessary
#print PL.necessary
#print axioms PL.necessary
#check PL.Puncturable.from_color
#print PL.Puncturable.from_color
#print axioms PL.Puncturable.from_color
#check PL.Puncturable.bounded
#print PL.Puncturable.bounded
#print axioms PL.Puncturable.bounded
#check PL.Puncturable.mesh_iff
#print PL.Puncturable.mesh_iff
#print axioms PL.Puncturable.mesh_iff
#check PL.Sphere.enclosed_mesh
#print PL.Sphere.enclosed_mesh
#print axioms PL.Sphere.enclosed_mesh
#check PL.Sphere.enclosed_mesh_iff
#print PL.Sphere.enclosed_mesh_iff
#print axioms PL.Sphere.enclosed_mesh_iff
#check PL.sphere_mesh_from_boundary
#print PL.sphere_mesh_from_boundary
#print axioms PL.sphere_mesh_from_boundary
#check PL.embedded_example
#print PL.embedded_example
#print axioms PL.embedded_example

section
#print PL.Neighborhood.Chart
example (m : IsCompact K) (k : HasKernel K) : Manifold K :=
  PL.Neighborhood.charts_kernel m k
example (d : PL.Puncturable K) (s : Surface K B) (x : X)
    (h : x ∈ K) (free : ∀ v ∈ B, ∀ i, v i ≠ x) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
      Nonempty (↥(U ∩ K) ≃ₜ ↥(V ∩ HalfSpace)) :=
  PL.Neighborhood.off_corners d s h free
example (s : PL.Sphere B) :
    (∃ K, Domain K ∧ Surface K B) ↔
      ∀ v ∈ B, ∀ i, PL.Neighborhood.Chart (PL.enclosed B) (v i) :=
  PL.Neighborhood.embedded_corners s
example (s : PL.Sphere B) :
    IsConnected (interior (PL.enclosed B)) ∧ IsConnected (PL.enclosed B)ᶜ ∧
    (PL.carrier B)ᶜ = interior (PL.enclosed B) ∪ (PL.enclosed B)ᶜ ∧
    Disjoint (interior (PL.enclosed B)) (PL.enclosed B)ᶜ ∧
    ∀ D : Set X, IsPreconnected D → D ⊆ (PL.carrier B)ᶜ →
      D ⊆ interior (PL.enclosed B) ∨ D ⊆ (PL.enclosed B)ᶜ :=
  PL.Neighborhood.separates s
end
#check PL.Neighborhood.radial_cont
#print PL.Neighborhood.radial_cont
#print axioms PL.Neighborhood.radial_cont
#check PL.Neighborhood.charts_kernel
#print PL.Neighborhood.charts_kernel
#print axioms PL.Neighborhood.charts_kernel
#check PL.Neighborhood.local_chart
#print PL.Neighborhood.local_chart
#print axioms PL.Neighborhood.local_chart
#check PL.Neighborhood.off_corners
#print PL.Neighborhood.off_corners
#print axioms PL.Neighborhood.off_corners
#check PL.Neighborhood.domain_iff_corners
#print PL.Neighborhood.domain_iff_corners
#print axioms PL.Neighborhood.domain_iff_corners
#check PL.Neighborhood.embedded_corners
#print PL.Neighborhood.embedded_corners
#print axioms PL.Neighborhood.embedded_corners
#check PL.Neighborhood.connected_side
#print PL.Neighborhood.connected_side
#print axioms PL.Neighborhood.connected_side
#check PL.Neighborhood.opposite
#print PL.Neighborhood.opposite
#print axioms PL.Neighborhood.opposite
#check PL.Neighborhood.both_sides
#print PL.Neighborhood.both_sides
#print axioms PL.Neighborhood.both_sides
#check PL.Neighborhood.separates
#print PL.Neighborhood.separates
#print axioms PL.Neighborhood.separates
#check Lift.Band.saturated
#print Lift.Band.saturated
#print axioms Lift.Band.saturated
#check Lift.Band.mix_face
#print Lift.Band.mix_face
#print axioms Lift.Band.mix_face
#check Lift.Band.faces
#print Lift.Band.faces
#print axioms Lift.Band.faces
#check Lift.Coherent.lower
#print Lift.Coherent.lower
#print axioms Lift.Coherent.lower
#check Lift.Coherent.free_poly
#print Lift.Coherent.free_poly
#print axioms Lift.Coherent.free_poly
#check Lift.Coherent.wall_proper
#print Lift.Coherent.wall_proper
#print axioms Lift.Coherent.wall_proper
#check Lift.Coherent.wall_cube
#print Lift.Coherent.wall_cube
#print axioms Lift.Coherent.wall_cube
#check Lift.Coherent.listed
#print Lift.Coherent.listed
#print axioms Lift.Coherent.listed
#check Lift.Coherent.solid
#print Lift.Coherent.solid
#print axioms Lift.Coherent.solid
#check Lift.Coherent.level
#print Lift.Coherent.level
#print axioms Lift.Coherent.level
#check Lift.Coherent.side_bound
#print Lift.Coherent.side_bound
#print axioms Lift.Coherent.side_bound
#check Lift.coherent_iff
#print Lift.coherent_iff
#print axioms Lift.coherent_iff
#check Lift.almost_iff_coherent
#print Lift.almost_iff_coherent
#print axioms Lift.almost_iff_coherent
#check Lift.Rise.ascent
#print Lift.Rise.ascent
#print axioms Lift.Rise.ascent
#check Lift.Rise.realize
#print Lift.Rise.realize
#print axioms Lift.Rise.realize
#check Lift.Across.free_sparse
#print Lift.Across.free_sparse
#print axioms Lift.Across.free_sparse
#check Lift.Across.plane
#print Lift.Across.plane
#print axioms Lift.Across.plane
#check Lift.Across.cut_rise
#print Lift.Across.cut_rise
#print axioms Lift.Across.cut_rise
#check Lift.Across.forest_coherent
#print Lift.Across.forest_coherent
#print axioms Lift.Across.forest_coherent
#check Lift.Across.solve_cuts
#print Lift.Across.solve_cuts
#print axioms Lift.Across.solve_cuts
#check Lift.Across.solve_forest
#print Lift.Across.solve_forest
#print axioms Lift.Across.solve_forest
#check Lift.Across.solve_two
#print Lift.Across.solve_two
#print axioms Lift.Across.solve_two
#check Lift.Across.free_solution
#print Lift.Across.free_solution
#print axioms Lift.Across.free_solution
#check Lift.Belt.Layout.diagonal_inside
#print Lift.Belt.Layout.diagonal_inside
#print axioms Lift.Belt.Layout.diagonal_inside
#check Lift.Belt.Layout.separate
#print Lift.Belt.Layout.separate
#print axioms Lift.Belt.Layout.separate
#check Lift.Belt.Layout.section_eq
#print Lift.Belt.Layout.section_eq
#print axioms Lift.Belt.Layout.section_eq
#check Lift.Belt.Layout.pair
#print Lift.Belt.Layout.pair
#print axioms Lift.Belt.Layout.pair
#check Lift.planar_bicuboid
#print Lift.planar_bicuboid
#print axioms Lift.planar_bicuboid
#check Lift.planar_two_free_only
#print Lift.planar_two_free_only
#print axioms Lift.planar_two_free_only
#check Lift.bicuboid_alternative
#print Lift.bicuboid_alternative
#print axioms Lift.bicuboid_alternative
#check Lift.Coherent.normalize
#print Lift.Coherent.normalize
#print axioms Lift.Coherent.normalize
#check Lift.Aff.through_four
#print Lift.Aff.through_four
#print axioms Lift.Aff.through_four
#check Lift.Belt.Layout.propagate
#print Lift.Belt.Layout.propagate
#print axioms Lift.Belt.Layout.propagate
#check Lift.Belt.Layout.one_belt
#print Lift.Belt.Layout.one_belt
#print axioms Lift.Belt.Layout.one_belt
#check Lift.warped_boundary_rigid
#print Lift.warped_boundary_rigid
#print axioms Lift.warped_boundary_rigid
#check Lift.warped_same_mesh
#print Lift.warped_same_mesh
#print axioms Lift.warped_same_mesh
#check Lift.warped_free_iff
#print Lift.warped_free_iff
#print axioms Lift.warped_free_iff
#check Lift.warped_free_checks
#print Lift.warped_free_checks
#print axioms Lift.warped_free_checks
#check Lift.warped_free_lower
#print Lift.warped_free_lower
#print axioms Lift.warped_free_lower
#check Lift.warped_sample_free
#print Lift.warped_sample_free
#print axioms Lift.warped_sample_free
#check Incidences.capacity
#print Incidences.capacity
#print axioms Incidences.capacity
#check Incidences.gap
#print Incidences.gap
#print axioms Incidences.gap
#check Incidences.two_at
#print Incidences.two_at
#print axioms Incidences.two_at
#check Incidences.ring_two
#print Incidences.ring_two
#print axioms Incidences.ring_two
#check Incidences.small_shared
#print Incidences.small_shared
#print axioms Incidences.small_shared
#check Incidences.warped_lower
#print Incidences.warped_lower
#print axioms Incidences.warped_lower
#check Incidences.complete_of_tight
#print Incidences.complete_of_tight
#print axioms Incidences.complete_of_tight
#check Incidences.four_cells
#print Incidences.four_cells
#print axioms Incidences.four_cells
#check Incidences.not_five
#print Incidences.not_five
#print axioms Incidences.not_five
#check Incidences.strict_five
#print Incidences.strict_five
#print axioms Incidences.strict_five
#check Incidences.bicuboid_gap
#print Incidences.bicuboid_gap
#print axioms Incidences.bicuboid_gap
#check Incidences.warped_six
#print Incidences.warped_six
#print axioms Incidences.warped_six
#check Incidences.sample_six
#print Incidences.sample_six
#print axioms Incidences.sample_six
#check bicuboid_two_iff
#print bicuboid_two_iff
#print axioms bicuboid_two_iff
#check bicuboid_small_iff
#print bicuboid_small_iff
#print axioms bicuboid_small_iff
#check warped_interval
#print warped_interval
#print axioms warped_interval
#check warped_small_obstruction
#print warped_small_obstruction
#print axioms warped_small_obstruction

section ExtraChecks

#print CPU.planeTest
#print CPU.surveyFace
#print CPU.survey
#print CPU.quickMachine
#print CPU.quickExecute
#print CPU.quickWord
#print CPU.quickBitRun
#print Lift.Across.DoubleHub
#print Lift.Across.HubForms
#print Lift.Across.nonContacts
#print Lift.Belt.Strip

example (w : HexInput) (P S) (a : Represents w P S) :
    (CPU.quickBitRun (Wire.encode w)).out = true ↔
      ∃ T : Finset (Set X), Mesh P S T :=
  CPU.quickBitRun_correct w P S a

example : ∃ a k : ℕ, ∀ w : HexInput,
    (CPU.quickBitRun (Wire.encode w)).ticks ≤ a * (1 + bitLength w)^k :=
  CPU.quickBitRun_polytime

example (S : Finset Tuple) (s : PL.Sphere S)
    (r : reflexCount (PL.enclosed S) S ≤ 1) (e : S.card % 2 = 0) :
    ∃ P, Domain P ∧ Surface P S ∧ PL.PLIso CubeExample.cube P ∧
      ∃ T : Finset (Set X), Mesh P S T ∧ T.card = 16108 * S.card :=
  PL.sphere_cubification_few s r e

example (P : Set X) (S : Finset Tuple) (d : Domain P) (s : Surface P S)
    (b : WarpedBicuboid S) (T : Finset (Set X)) (m : Mesh P S T) :
    7 ≤ T.card :=
  warped_seven_general d s b m

example (P : Set X) (S : Finset Tuple) (d : Domain P) (s : Surface P S)
    (T : Finset (Set X)) (m : Mesh P S T) (h) (r : Lift.RegularLift P T h) :
    ∀ A, Facet P A ↔ ∃ v ∈ S, A = body v :=
  r.forces_facets d s m

example (P : Set X) (S : Finset Tuple) (d : Domain P) (s : Surface P S)
    (b : WarpedBicuboid S) (T : Finset (Set X)) (m : Mesh P S T)
    (h) (r : Lift.Coherent P T h) :
    Lift.Admissible P S ∧ 10 ≤ T.card ∧
      ∃ f, Lift.Aff f ∧ Lift.RegularLift P T (fun x => h x - f x) :=
  Lift.warped_coherent_input d s b m r

end ExtraChecks
#check CPU.scanAll_ok
#print CPU.scanAll_ok
#print axioms CPU.scanAll_ok
#check CPU.scanAll_ticks
#print CPU.scanAll_ticks
#print axioms CPU.scanAll_ticks
#check CPU.survey_value
#print CPU.survey_value
#print axioms CPU.survey_value
#check CPU.survey_cost
#print CPU.survey_cost
#print axioms CPU.survey_cost
#check CPU.survey_registers
#print CPU.survey_registers
#print axioms CPU.survey_registers
#check CPU.quickMachine_value
#print CPU.quickMachine_value
#print axioms CPU.quickMachine_value
#check CPU.quickExecute_value
#print CPU.quickExecute_value
#print axioms CPU.quickExecute_value
#check CPU.support_path
#print CPU.support_path
#print axioms CPU.support_path
#check CPU.quickExecute_cost
#print CPU.quickExecute_cost
#print axioms CPU.quickExecute_cost
#check CPU.quick_capacity
#print CPU.quick_capacity
#print axioms CPU.quick_capacity
#check CPU.quickBitRun_value
#print CPU.quickBitRun_value
#print axioms CPU.quickBitRun_value
#check CPU.quickBitRun_correct
#print CPU.quickBitRun_correct
#print axioms CPU.quickBitRun_correct
#check CPU.quickBitRun_polytime
#print CPU.quickBitRun_polytime
#print axioms CPU.quickBitRun_polytime
#check CPU.quickBitRun_cube
#print CPU.quickBitRun_cube
#print axioms CPU.quickBitRun_cube
#check PL.EdgeProof.one_reflex_kernel
#print PL.EdgeProof.one_reflex_kernel
#print axioms PL.EdgeProof.one_reflex_kernel
#check PL.Sphere.few_kernel
#print PL.Sphere.few_kernel
#print axioms PL.Sphere.few_kernel
#check PL.Sphere.kernel_domain
#print PL.Sphere.kernel_domain
#print axioms PL.Sphere.kernel_domain
#check PL.Sphere.kernel_extension
#print PL.Sphere.kernel_extension
#print axioms PL.Sphere.kernel_extension
#check PL.Sphere.few_ball
#print PL.Sphere.few_ball
#print axioms PL.Sphere.few_ball
#check PL.Sphere.convex_iff
#print PL.Sphere.convex_iff
#print axioms PL.Sphere.convex_iff
#check PL.Sphere.few_tets
#print PL.Sphere.few_tets
#print axioms PL.Sphere.few_tets
#check PL.sphere_cubification_few
#print PL.sphere_cubification_few
#print axioms PL.sphere_cubification_few
#check PL.Sphere.few_example
#print PL.Sphere.few_example
#print axioms PL.Sphere.few_example
#check Lift.Across.quad_scale
#print Lift.Across.quad_scale
#print axioms Lift.Across.quad_scale
#check Lift.Across.four_touch
#print Lift.Across.four_touch
#print axioms Lift.Across.four_touch
#check Lift.Across.match_right
#print Lift.Across.match_right
#print axioms Lift.Across.match_right
#check Lift.Across.DoubleHub.forms
#print Lift.Across.DoubleHub.forms
#print axioms Lift.Across.DoubleHub.forms
#check Lift.Across.HubForms.rise
#print Lift.Across.HubForms.rise
#print axioms Lift.Across.HubForms.rise
#check Lift.Across.DoubleHub.coherent
#print Lift.Across.DoubleHub.coherent
#print axioms Lift.Across.DoubleHub.coherent
#check Lift.Across.missing_bound
#print Lift.Across.missing_bound
#print axioms Lift.Across.missing_bound
#check Lift.Across.double_of_dense
#print Lift.Across.double_of_dense
#print axioms Lift.Across.double_of_dense
#check Lift.Across.six_hubs
#print Lift.Across.six_hubs
#print axioms Lift.Across.six_hubs
#check Lift.RegularLift.forces_facets
#print Lift.RegularLift.forces_facets
#print axioms Lift.RegularLift.forces_facets
#check Lift.RegularLift.input
#print Lift.RegularLift.input
#print axioms Lift.RegularLift.input
#check Lift.RegularLift.count
#print Lift.RegularLift.count
#print axioms Lift.RegularLift.count
#check Lift.Belt.Strip.off_end
#print Lift.Belt.Strip.off_end
#print axioms Lift.Belt.Strip.off_end
#check Lift.Belt.Strip.propagate
#print Lift.Belt.Strip.propagate
#print axioms Lift.Belt.Strip.propagate
#check Lift.seam_rigid
#print Lift.seam_rigid
#print axioms Lift.seam_rigid
#check Lift.warped_coherent_input
#print Lift.warped_coherent_input
#print axioms Lift.warped_coherent_input
#check six_coherent
#print six_coherent
#print axioms six_coherent
#check warped_seven
#print warped_seven
#print axioms warped_seven
#check warped_range
#print warped_range
#print axioms warped_range
#check warped_sample_lower
#print warped_sample_lower
#print axioms warped_sample_lower
#check Lift.Across.chart_away
#print Lift.Across.chart_away
#print axioms Lift.Across.chart_away
#check Lift.Across.incident_chain
#print Lift.Across.incident_chain
#print axioms Lift.Across.incident_chain
#check Lift.Rise.common_value
#print Lift.Rise.common_value
#print axioms Lift.Rise.common_value
#check Lift.Rise.panel_values
#print Lift.Rise.panel_values
#print axioms Lift.Rise.panel_values
#check Lift.Across.clique_bound
#print Lift.Across.clique_bound
#print axioms Lift.Across.clique_bound
#check Lift.Across.six_slots
#print Lift.Across.six_slots
#print axioms Lift.Across.six_slots
#check Lift.Across.two_exterior
#print Lift.Across.two_exterior
#print axioms Lift.Across.two_exterior
#check Lift.Across.six_conflict
#print Lift.Across.six_conflict
#print axioms Lift.Across.six_conflict
#check Lift.Across.six_no_row
#print Lift.Across.six_no_row
#print axioms Lift.Across.six_no_row
#check warped_seven_general
#print warped_seven_general
#print axioms warped_seven_general
#check small_iff_planar
#print small_iff_planar
#print axioms small_iff_planar
section RayChecks

#print Beyond
#print ReflexRays
#print ReflexFan
#print PL.Neighborhood.CornerCone
#print PL.Neighborhood.adjacent
#print PL.Neighborhood.TrivalentAt
#print PL.Neighborhood.ListedPoint
#print PL.Neighborhood.FacingPlanes
#print NormalAtPanel
#print NormalList
#print StrictSide
#print Room
#print FourSides

example (P : Set X) (S : Finset Tuple) (d : Domain P) (s : Surface P S) (x : X) :
    (x ∈ interior P ∧ ∀ a b, Edge S {a,b} → Reflex P {a,b} →
      ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (0:ℝ) r,
      Cone.ray ((1/2:ℝ) • (a+b)) ((1/2:ℝ) • (a+b)-x) t ∉ P) ↔
      Cone.Visible P x := reflex_rays_iff d s

example (S : Finset Tuple) (s : PL.Sphere S) (x : X)
    (g : ReflexRays (PL.enclosed S) S x) (a : S.card % 2 = 0) :
    Domain (PL.enclosed S) ∧ Surface (PL.enclosed S) S ∧
    PL.PLIso CubeExample.cube (PL.enclosed S) ∧
      (∀ δ, ∃ T, Triangulation (PL.enclosed S) S δ T ∧ T.card = 2 * S.card) ∧
      ∃ C, Mesh (PL.enclosed S) S C ∧ C.card = 16108 * S.card :=
  PL.sphere_cubification_rays s g a

example (P : Set X) (S : Finset Tuple) (d : PL.Puncturable P) (s : Surface P S)
    (x : X) (m : x ∈ frontier P) :
    (∃ u : X, ∀ v ∈ S, x ∈ body v → ∀ w ∈ S, x ∈ body w →
      ∃ L : X →ₗ[ℝ] ℝ, 0 < L u ∧ (∀ i, L x ≤ L (v i)) ∧ (∀ j, L (w j) ≤ L x)) ↔
      LocalKernel P x :=
  PL.Neighborhood.facing_iff d.compact.isClosed d.solid s m

example (P : Set X) (S : Finset Tuple) (d : Domain P) (s : Surface P S)
    (x : X) (m : x ∈ frontier P) (fan : ReflexFan P S x) :
    HasKernel P ↔ PL.Neighborhood.FacingPlanes S x :=
  fan_iff_planes (PL.puncturable_of_domain d) s m fan

example (P : Set X) (S : Finset Tuple) (d : Domain P) (s : Surface P S) :
    ∃ L, NormalList P S L ∧
     (HasKernel P ↔ ∀ J : Finset Tuple, J ⊆ S → J.card ≤ 4 →
        ∃ z, ∀ v ∈ J, L v z < L v (v 0)) := by
  obtain ⟨L,g⟩ := normal_list ⟨d.compact,d.solid⟩ s
  refine ⟨L,g,?_⟩
  rw [g.four ⟨d.compact,d.solid⟩ d.connected.nonempty s]
  exact ⟨fun h J a b => let ⟨z,t⟩ := h J a b; ⟨z,room_iff.mp t⟩,
    fun h J a b => let ⟨z,t⟩ := h J a b; ⟨z,room_iff.mpr t⟩⟩

end RayChecks

#check Unbent.dilate
#print Unbent.dilate
#print axioms Unbent.dilate
#check Unbent.outside_prefix
#print Unbent.outside_prefix
#print axioms Unbent.outside_prefix
#check Unbent.beyond_iff
#print Unbent.beyond_iff
#print axioms Unbent.beyond_iff
#check Unbent.beyond_open
#print Unbent.beyond_open
#print axioms Unbent.beyond_open
#check Unbent.exclude_by_exit
#print Unbent.exclude_by_exit
#print axioms Unbent.exclude_by_exit
#check Unbent.grid_rays
#print Unbent.grid_rays
#print axioms Unbent.grid_rays
#check Unbent.reflex_open
#print Unbent.reflex_open
#print axioms Unbent.reflex_open
#check Unbent.reached
#print Unbent.reached
#print axioms Unbent.reached
#check Unbent.visible_outside
#print Unbent.visible_outside
#print axioms Unbent.visible_outside
#check reflex_rays_iff
#print reflex_rays_iff
#print axioms reflex_rays_iff
#check kernel_iff_reflex_rays
#print kernel_iff_reflex_rays
#print axioms kernel_iff_reflex_rays
#check fan_kernel
#print fan_kernel
#print axioms fan_kernel
#check tested_tets
#print tested_tets
#print axioms tested_tets
#check tested_hex
#print tested_hex
#print axioms tested_hex
#check fan_bound
#print fan_bound
#print axioms fan_bound
#check PL.EdgeProof.reflex_rays_iff
#print PL.EdgeProof.reflex_rays_iff
#print axioms PL.EdgeProof.reflex_rays_iff
#check PL.EdgeProof.fan_kernel
#print PL.EdgeProof.fan_kernel
#print axioms PL.EdgeProof.fan_kernel
#check PL.Sphere.ray_test
#print PL.Sphere.ray_test
#print axioms PL.Sphere.ray_test
#check PL.Sphere.ray_kernel
#print PL.Sphere.ray_kernel
#print axioms PL.Sphere.ray_kernel
#check PL.Sphere.ray_ball
#print PL.Sphere.ray_ball
#print axioms PL.Sphere.ray_ball
#check PL.sphere_cubification_rays
#print PL.sphere_cubification_rays
#print axioms PL.sphere_cubification_rays
#check Bend.determined
#print Bend.determined
#print axioms Bend.determined
#check Bend.ray_example
#print Bend.ray_example
#print axioms Bend.ray_example
#check PL.puncturable_iff
#print PL.puncturable_iff
#print axioms PL.puncturable_iff
#check PL.puncturable_of_domain
#print PL.puncturable_of_domain
#print axioms PL.puncturable_of_domain
#check PL.Neighborhood.many_planes
#print PL.Neighborhood.many_planes
#print axioms PL.Neighborhood.many_planes
#check PL.Neighborhood.CornerCone.kernel
#print PL.Neighborhood.CornerCone.kernel
#print axioms PL.Neighborhood.CornerCone.kernel
#check PL.Neighborhood.domain_of_cones
#print PL.Neighborhood.domain_of_cones
#print axioms PL.Neighborhood.domain_of_cones
#check PL.Neighborhood.ListedPoint.corner
#print PL.Neighborhood.ListedPoint.corner
#print axioms PL.Neighborhood.ListedPoint.corner
#check PL.Neighborhood.adjacent_finite
#print PL.Neighborhood.adjacent_finite
#print axioms PL.Neighborhood.adjacent_finite
#check PL.Neighborhood.neighbors_half
#print PL.Neighborhood.neighbors_half
#print axioms PL.Neighborhood.neighbors_half
#check PL.Neighborhood.orient_faces
#print PL.Neighborhood.orient_faces
#print axioms PL.Neighborhood.orient_faces
#check PL.Neighborhood.TrivalentAt.cone
#print PL.Neighborhood.TrivalentAt.cone
#print axioms PL.Neighborhood.TrivalentAt.cone
#check PL.Neighborhood.trivalent_chart
#print PL.Neighborhood.trivalent_chart
#print axioms PL.Neighborhood.trivalent_chart
#check PL.Neighborhood.check_high_valence
#print PL.Neighborhood.check_high_valence
#print axioms PL.Neighborhood.check_high_valence
#check PL.Neighborhood.embedded_high_valence
#print PL.Neighborhood.embedded_high_valence
#print axioms PL.Neighborhood.embedded_high_valence
#check PL.Neighborhood.CornerCone.facing
#print PL.Neighborhood.CornerCone.facing
#print axioms PL.Neighborhood.CornerCone.facing
#check PL.Neighborhood.two_views
#print PL.Neighborhood.two_views
#print axioms PL.Neighborhood.two_views
#check PL.Neighborhood.matrix_kernel
#print PL.Neighborhood.matrix_kernel
#print axioms PL.Neighborhood.matrix_kernel
#check PL.Neighborhood.FacingPlanes.kernel
#print PL.Neighborhood.FacingPlanes.kernel
#print axioms PL.Neighborhood.FacingPlanes.kernel
#check PL.Neighborhood.split_views
#print PL.Neighborhood.split_views
#print axioms PL.Neighborhood.split_views
#check PL.Neighborhood.facing_of_kernel
#print PL.Neighborhood.facing_of_kernel
#print axioms PL.Neighborhood.facing_of_kernel
#check PL.Neighborhood.facing_iff
#print PL.Neighborhood.facing_iff
#print axioms PL.Neighborhood.facing_iff
#check PL.Neighborhood.domain_test
#print PL.Neighborhood.domain_test
#print axioms PL.Neighborhood.domain_test
#check PL.Neighborhood.sphere_test
#print PL.Neighborhood.sphere_test
#print axioms PL.Neighborhood.sphere_test
#check PL.Neighborhood.ListedPoint.local_view
#print PL.Neighborhood.ListedPoint.local_view
#print axioms PL.Neighborhood.ListedPoint.local_view
#check corner_fan_bounds
#print corner_fan_bounds
#print axioms corner_fan_bounds
#check PL.Sphere.corner_fan
#print PL.Sphere.corner_fan
#print axioms PL.Sphere.corner_fan
#check PL.sphere_cubification_fan
#print PL.sphere_cubification_fan
#print axioms PL.sphere_cubification_fan
#check facing_of_global
#print facing_of_global
#print axioms facing_of_global
#check fan_iff_planes
#print fan_iff_planes
#print axioms fan_iff_planes
#check PL.Sphere.fan_iff
#print PL.Sphere.fan_iff
#print axioms PL.Sphere.fan_iff
#check PL.Sphere.fan_ball
#print PL.Sphere.fan_ball
#print axioms PL.Sphere.fan_ball
#check PanelTest.center
#print PanelTest.center
#print axioms PanelTest.center
#check PanelTest.within
#print PanelTest.within
#print axioms PanelTest.within
#check PanelTest.orient
#print PanelTest.orient
#print axioms PanelTest.orient
#check normal_list
#print normal_list
#print axioms normal_list
#check NormalAtPanel.extend
#print NormalAtPanel.extend
#print axioms NormalAtPanel.extend
#check NormalAtPanel.necessary
#print NormalAtPanel.necessary
#print axioms NormalAtPanel.necessary
#check NormalList.regular
#print NormalList.regular
#print axioms NormalList.regular
#check NormalList.visible
#print NormalList.visible
#print axioms NormalList.visible
#check NormalList.has_kernel
#print NormalList.has_kernel
#print axioms NormalList.has_kernel
#check room_four
#print room_four
#print axioms room_four
#check NormalList.four
#print NormalList.four
#print axioms NormalList.four
#check obstruction_four
#print obstruction_four
#print axioms obstruction_four
#check NormalList.rays
#print NormalList.rays
#print axioms NormalList.rays
#check four_side_bound
#print four_side_bound
#print axioms four_side_bound
#check PL.Sphere.has_normals
#print PL.Sphere.has_normals
#print axioms PL.Sphere.has_normals
#check PL.Sphere.four
#print PL.Sphere.four
#print axioms PL.Sphere.four
#check PL.sphere_cubification_four
#print PL.sphere_cubification_four
#print axioms PL.sphere_cubification_four

section SegmentChecks
open Lift Lift.Zono

example {n : ℕ} (D : Lift.Zono.Data n) (B : Finset Tuple)
    (a : Admissible D.solid B) :
    (∃ C h, Mesh D.solid B C ∧ Coherent D.solid C h ∧ C.card = Nat.choose n 3) ∧
    (∃ C h, Mesh D.solid B C ∧ RegularLift D.solid C h ∧ C.card ≤ Nat.choose n 3 + B.card) ∧
    ∃ Q, Almost D.solid Q ∧ Nat.card (View.Side D.solid Q) ≤ Nat.choose n 3 + B.card :=
  Lift.Zono.Data.solve D a

example {n : ℕ} (D : Lift.Zono.Data n) (B : Finset Tuple)
    (a : Admissible D.solid B) : Nat.choose n 2 * 2 ≤ B.card := D.panels a

example {n : ℕ} (K : Set X) (B : Finset Tuple) (a : Admissible K B)
    (p : X) (v : Fin n → X)
    (e : K = {x | ∃ t : Fin n → ℝ, (∀ i, t i ∈ Icc (0:ℝ) 1) ∧
      p + ∑ i, t i • v i = x}) :
    (∃ k, 3 ≤ k ∧ k ≤ n ∧ ∃ C h, Mesh K B C ∧ Coherent K C h ∧ C.card = Nat.choose k 3) ∧
    (∃ C h, Mesh K B C ∧ RegularLift K C h ∧ C.card ≤ Nat.choose n 3 + B.card) ∧
    ∃ Q, Almost K Q ∧ Nat.card (View.Side K Q) ≤ Nat.choose n 3 + B.card :=
  Lift.Zono.segment_sum (n := n) a ⟨⟨p,v⟩,e.symm⟩

example (K : Set X) (B : Finset Tuple) (a : Admissible K B)
    (s : ∃ (n : ℕ) (p : X) (v : Fin n → X), K = {x | ∃ t : Fin n → ℝ,
      (∀ i, t i ∈ Icc (0:ℝ) 1) ∧ p + ∑ i, t i • v i = x}) :
    (∃ C h, Mesh K B C ∧ RegularLift K C h ∧
      C.card ≤ Nat.choose (Nat.sqrt B.card + 1) 3 + B.card) ∧
    ∃ Q, Almost K Q ∧ Nat.card (View.Side K Q) ≤
      Nat.choose (Nat.sqrt B.card + 1) 3 + B.card := by
  obtain ⟨n,p,v,e⟩ := s
  exact Lift.Zono.panel_bound a ⟨n,⟨p,v⟩,e.symm⟩

example : Lift.Zono.IsSegmentSum CubeExample.cube 3 ∧
    ∃ B, Admissible CubeExample.cube B ∧ B.card = 6 := Lift.Zono.unit
end SegmentChecks
#check Lift.Zono.bounds
#print Lift.Zono.bounds
#print axioms Lift.Zono.bounds
#check Lift.Zono.Data
#print Lift.Zono.Data
#print axioms Lift.Zono.Data
#check Lift.Zono.Data.solid
#print Lift.Zono.Data.solid
#print axioms Lift.Zono.Data.solid
#check Lift.Zono.Data.point
#print Lift.Zono.Data.point
#print axioms Lift.Zono.Data.point
#check Lift.Zono.Data.plane
#print Lift.Zono.Data.plane
#print axioms Lift.Zono.Data.plane
#check Lift.Zono.Data.generic
#print Lift.Zono.Data.generic
#print axioms Lift.Zono.Data.generic
#check Lift.Zono.Data.level
#print Lift.Zono.Data.level
#print axioms Lift.Zono.Data.level
#check Lift.Zono.Data.region
#print Lift.Zono.Data.region
#print axioms Lift.Zono.Data.region
#check Lift.Zono.Data.choose_height
#print Lift.Zono.Data.choose_height
#print axioms Lift.Zono.Data.choose_height
#check Lift.Zono.Data.unique_plane
#print Lift.Zono.Data.unique_plane
#print axioms Lift.Zono.Data.unique_plane
#check Lift.Zono.Data.level_le
#print Lift.Zono.Data.level_le
#print axioms Lift.Zono.Data.level_le
#check Lift.Zono.Data.first_variation
#print Lift.Zono.Data.first_variation
#print axioms Lift.Zono.Data.first_variation
#check Lift.Zono.Data.nonascent
#print Lift.Zono.Data.nonascent
#print axioms Lift.Zono.Data.nonascent
#check Lift.Zono.Data.best_mem
#print Lift.Zono.Data.best_mem
#print axioms Lift.Zono.Data.best_mem
#check Lift.Zono.Data.region_witness
#print Lift.Zono.Data.region_witness
#print axioms Lift.Zono.Data.region_witness
#check Lift.Zono.Data.boundary_unique
#print Lift.Zono.Data.boundary_unique
#print axioms Lift.Zono.Data.boundary_unique
#check Lift.Zono.Data.frontier_extreme
#print Lift.Zono.Data.frontier_extreme
#print axioms Lift.Zono.Data.frontier_extreme
#check Lift.Zono.face_transport
#print Lift.Zono.face_transport
#print axioms Lift.Zono.face_transport
#check Lift.Zono.prism
#print Lift.Zono.prism
#print axioms Lift.Zono.prism
#check Lift.Zono.Data.meet
#print Lift.Zono.Data.meet
#print axioms Lift.Zono.Data.meet
#check Lift.Zono.Data.belongs
#print Lift.Zono.Data.belongs
#print axioms Lift.Zono.Data.belongs
#check Lift.Zono.Data.mesh
#print Lift.Zono.Data.mesh
#print axioms Lift.Zono.Data.mesh
#check Lift.Zono.Data.coherent
#print Lift.Zono.Data.coherent
#print axioms Lift.Zono.Data.coherent
#check Lift.Zono.Data.permute
#print Lift.Zono.Data.permute
#print axioms Lift.Zono.Data.permute
#check Lift.Zono.Data.cell_count
#print Lift.Zono.Data.cell_count
#print axioms Lift.Zono.Data.cell_count
#check Lift.Zono.Data.solve
#print Lift.Zono.Data.solve
#print axioms Lift.Zono.Data.solve
#check Lift.Zono.SumData
#print Lift.Zono.SumData
#print axioms Lift.Zono.SumData
#check Lift.Zono.SumData.solid
#print Lift.Zono.SumData.solid
#print axioms Lift.Zono.SumData.solid
#check Lift.Zono.SumData.reduced
#print Lift.Zono.SumData.reduced
#print axioms Lift.Zono.SumData.reduced
#check Lift.Zono.IsSegmentSum
#print Lift.Zono.IsSegmentSum
#print axioms Lift.Zono.IsSegmentSum
#check Lift.Zono.in_panel
#print Lift.Zono.in_panel
#print axioms Lift.Zono.in_panel
#check Lift.Zono.four_points
#print Lift.Zono.four_points
#print axioms Lift.Zono.four_points
#check Lift.Zono.SumData.codes
#print Lift.Zono.SumData.codes
#print axioms Lift.Zono.SumData.codes
#check Lift.Zono.SumData.pattern
#print Lift.Zono.SumData.pattern
#print axioms Lift.Zono.SumData.pattern
#check Lift.Zono.SumData.general
#print Lift.Zono.SumData.general
#print axioms Lift.Zono.SumData.general
#check Lift.Zono.SumData.ready
#print Lift.Zono.SumData.ready
#print axioms Lift.Zono.SumData.ready
#check Lift.Zono.SumData.merge_solid
#print Lift.Zono.SumData.merge_solid
#print axioms Lift.Zono.SumData.merge_solid
#check Lift.Zono.SumData.fewer
#print Lift.Zono.SumData.fewer
#print axioms Lift.Zono.SumData.fewer
#check Lift.Zono.SumData.normalize
#print Lift.Zono.SumData.normalize
#print axioms Lift.Zono.SumData.normalize
#check Lift.Zono.Data.zeros
#print Lift.Zono.Data.zeros
#print axioms Lift.Zono.Data.zeros
#check Lift.Zono.Data.common_zero
#print Lift.Zono.Data.common_zero
#print axioms Lift.Zono.Data.common_zero
#check Lift.Zono.Data.panel_peak
#print Lift.Zono.Data.panel_peak
#print axioms Lift.Zono.Data.panel_peak
#check Lift.Zono.Data.pair_form
#print Lift.Zono.Data.pair_form
#print axioms Lift.Zono.Data.pair_form
#check Lift.Zono.Data.panels
#print Lift.Zono.Data.panels
#print axioms Lift.Zono.Data.panels
#check Lift.Zono.segment_sum
#print Lift.Zono.segment_sum
#print axioms Lift.Zono.segment_sum
#check Lift.Zono.sqrt_bound
#print Lift.Zono.sqrt_bound
#print axioms Lift.Zono.sqrt_bound
#check Lift.Zono.panel_bound
#print Lift.Zono.panel_bound
#print axioms Lift.Zono.panel_bound
#check Lift.Zono.unit
#print Lift.Zono.unit
#print axioms Lift.Zono.unit

section FourChecks
open PL.Neighborhood

example {K : Set X} {B : Finset Tuple} (s : Surface K B)
    (p : X) (m : ∃ v ∈ B, ∃ i, v i = p)
    (h : {x | Edge B {p,x}}.ncard ≤ 4) :
    ∃ d : X, ∀ v ∈ B, p ∈ body v → ∀ w ∈ B, p ∈ body w →
      ∃ L : X →ₗ[ℝ] ℝ, 0 < L d ∧ (∀ i, L p ≤ L (v i)) ∧ (∀ j, L (w j) ≤ L p) :=
  four_facing s m h

example {B : Finset Tuple} (s : PL.Sphere B) :
    (∃ K, Domain K ∧ Surface K B) ↔ ∀ p, ListedPoint B p →
      5 ≤ (adjacent B p).ncard → ¬ FacingPlanes B p → Chart (PL.enclosed B) p :=
  sphere_five s

example {B : Finset Tuple} (s : PL.Sphere B)
    (h : ∀ p, (∃ v ∈ B, ∃ i, v i = p) → {x | Edge B {p,x}}.ncard ≤ 4) :
    Domain (PL.enclosed B) ∧ Surface (PL.enclosed B) B := four_domain s h

example {K : Set X} {B : Finset Tuple} {p : X} (d : Domain K) (s : Surface K B)
    (m : ListedPoint B p) (h : {x | Edge B {p,x}}.ncard ≤ 4)
    (f : ReflexFan K B p) :
    (∀ δ, ∃ T, Triangulation K B δ T ∧ T.card = 2 * B.card) ∧
      (B.card % 2 = 0 → ∃ C, Mesh K B C ∧ C.card = 16108 * B.card) :=
  four_fan_bounds d s m h f

example {B : Finset Tuple} {p : X} (s : PL.Sphere B) (m : ListedPoint B p)
    (h : {x | Edge B {p,x}}.ncard ≤ 4) (f : ReflexFan (PL.enclosed B) B p)
    (even : B.card % 2 = 0) :
    ∃ K, Domain K ∧ Surface K B ∧ PL.Ball K ∧ ∃ C, Mesh K B C ∧ C.card = 16108 * B.card :=
  PL.sphere_cubification_four_fan s m h f even

example {B : Finset Tuple} (s : PL.Sphere B) (h : Bicuboid B) :
    Domain (PL.enclosed B) ∧ Surface (PL.enclosed B) B ∧
      ∃ C, Mesh (PL.enclosed B) B C ∧ C.card ≤ (385568 * (16385 * 4096)) * 10^3 ∧
        (RationalSurface B → RationalMesh C) ∧ (WarpedBicuboid B → 7 ≤ C.card) :=
  PL.Sphere.bicuboid s h

end FourChecks
#check PL.Neighborhood.Spoke
#print PL.Neighborhood.Spoke
#print axioms PL.Neighborhood.Spoke
#check PL.Neighborhood.Linked
#print PL.Neighborhood.Linked
#print axioms PL.Neighborhood.Linked
#check PL.Neighborhood.Linked.swap
#print PL.Neighborhood.Linked.swap
#print axioms PL.Neighborhood.Linked.swap
#check PL.Neighborhood.spokes_unique
#print PL.Neighborhood.spokes_unique
#print axioms PL.Neighborhood.spokes_unique
#check PL.Neighborhood.link_degree
#print PL.Neighborhood.link_degree
#print axioms PL.Neighborhood.link_degree
#check PL.Neighborhood.RingAt
#print PL.Neighborhood.RingAt
#print axioms PL.Neighborhood.RingAt
#check PL.Neighborhood.link_pair
#print PL.Neighborhood.link_pair
#print axioms PL.Neighborhood.link_pair
#check PL.Neighborhood.ring_at
#print PL.Neighborhood.ring_at
#print axioms PL.Neighborhood.ring_at
#check PL.Neighborhood.RingAt.sides
#print PL.Neighborhood.RingAt.sides
#print axioms PL.Neighborhood.RingAt.sides
#check PL.Neighborhood.cross_ray
#print PL.Neighborhood.cross_ray
#print axioms PL.Neighborhood.cross_ray
#check PL.Neighborhood.no_cross
#print PL.Neighborhood.no_cross
#print axioms PL.Neighborhood.no_cross
#check PL.Neighborhood.Across
#print PL.Neighborhood.Across
#print axioms PL.Neighborhood.Across
#check PL.Neighborhood.Frame
#print PL.Neighborhood.Frame
#print axioms PL.Neighborhood.Frame
#check PL.Neighborhood.Frame.resolve
#print PL.Neighborhood.Frame.resolve
#print axioms PL.Neighborhood.Frame.resolve
#check PL.Neighborhood.RingAt.diagonal
#print PL.Neighborhood.RingAt.diagonal
#print axioms PL.Neighborhood.RingAt.diagonal
#check PL.Neighborhood.RingAt.choose
#print PL.Neighborhood.RingAt.choose
#print axioms PL.Neighborhood.RingAt.choose
#check PL.Neighborhood.panel_side
#print PL.Neighborhood.panel_side
#print axioms PL.Neighborhood.panel_side
#check PL.Neighborhood.tune
#print PL.Neighborhood.tune
#print axioms PL.Neighborhood.tune
#check PL.Neighborhood.Across.pick
#print PL.Neighborhood.Across.pick
#print axioms PL.Neighborhood.Across.pick
#check PL.Neighborhood.RingAt.facing
#print PL.Neighborhood.RingAt.facing
#print axioms PL.Neighborhood.RingAt.facing
#check PL.Neighborhood.four_facing
#print PL.Neighborhood.four_facing
#print axioms PL.Neighborhood.four_facing
#check PL.Neighborhood.four_chart
#print PL.Neighborhood.four_chart
#print axioms PL.Neighborhood.four_chart
#check PL.Neighborhood.domain_five
#print PL.Neighborhood.domain_five
#print axioms PL.Neighborhood.domain_five
#check PL.Neighborhood.sphere_five
#print PL.Neighborhood.sphere_five
#print axioms PL.Neighborhood.sphere_five
#check PL.Neighborhood.four_domain
#print PL.Neighborhood.four_domain
#print axioms PL.Neighborhood.four_domain
#check four_fan_bounds
#print four_fan_bounds
#print axioms four_fan_bounds
#check PL.sphere_cubification_four_fan
#print PL.sphere_cubification_four_fan
#print axioms PL.sphere_cubification_four_fan
#check ring_step
#print ring_step
#print axioms ring_step
#check panel_steps
#print panel_steps
#print axioms panel_steps
#check Bicuboid.four
#print Bicuboid.four
#print axioms Bicuboid.four
#check PL.Sphere.bicuboid
#print PL.Sphere.bicuboid
#print axioms PL.Sphere.bicuboid
#check Warp.degree_four
#print Warp.degree_four
#print axioms Warp.degree_four
end PolyHex.Prescribed.Unnumbered
