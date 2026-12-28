import FacetImages
import TopologicalEquivalence
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

open FacetChart HexSupport
variable {F q H : ℕ} {Q : Grid K F q}

theorem boundary_index (M : Output Q) (j : Fin (M.I+F)) :
    (M.face j).body ⊆ frontier K ↔ M.I ≤ j.val := by
  constructor
  · intro h
    obtain ⟨i,k,e⟩ := named_facet M.inc j
    have a : Facet (M.mesh.cell i).body (M.face j).body :=
      (M.listed i _).mpr ⟨k,by rw [e]⟩
    obtain ⟨f,b⟩ := (M.exact_facets _).mp ⟨⟨i,a⟩,h⟩
    have eq := M.ids (b.trans (M.boundary f).symm)
    rw [eq]
    exact Nat.le_add_right _ _
  · intro h
    let f : Fin F := ⟨j.val-M.I,by omega⟩
    have eq : j = Fin.natAdd M.I f := Fin.ext (Nat.add_sub_of_le h).symm
    rw [eq,M.boundary]
    exact fun x hx => (Q.skin x).mpr ⟨f,hx⟩

theorem realize_table (M : Output Q)
    (P : ∀ i, Planes (M.mesh.cell i).corner)
    (names : ∀ i k, (M.face (M.inc.slot i k)).body = sideBody (M.mesh.cell i).corner k) :
    Nonempty (TopoTable Q M.H M.I) := by
  let t := fun i => tile (P i)
  have same (i) : (t i).region = (M.mesh.cell i).body :=
    (region (P i)).trans (M.mesh.cell i).hull.symm
  have points (i) : (t i).site = (M.mesh.cell i).corner := site (P i)
  have arc (i u v) (adj : Adj u v) : (t i).arc u v =
      segment ℝ ((M.mesh.cell i).corner u) ((M.mesh.cell i).corner v) := image_arc (P i) u v adj
  have link (i x y S) : (t i).link x y S ↔ Occurs (M.mesh.cell i) x y ∧ S = segment ℝ x y := by
    rw [CurvedCell.link,points]
    constructor
    · rintro ⟨u,v,h,rfl,rfl,rfl⟩
      exact ⟨⟨u,v,h,rfl,rfl⟩,arc i u v h⟩
    · rintro ⟨⟨u,v,h,rfl,rfl⟩,rfl⟩
      exact ⟨u,v,h,rfl,rfl,arc i u v h⟩
  refine ⟨⟨t,?_,?_,?_,?_,?_,M.inc,fun j => (M.face j).body,M.ids,?_,M.boundary,
    boundary_index M,?_,?_⟩⟩
  · intro x
    simp only [same,M.mesh.cover]
  · intro i j ne
    rw [same,same]
    exact M.lattice.disjoint_of_ne ne
  · intro i j
    rw [same,same]
    have ex := M.mesh.meet i j
    have cv := (M.mesh.cell i).convex.inter (M.mesh.cell j).convex
    obtain ⟨U,h,eq⟩ := ((M.mesh.cell i).face_iff_subcube _).mp ⟨cv,ex⟩
    exact ⟨CubeExample.cell.cornerHull U,convex_convexHull ℝ _,CubeExample.cell.subcube_extreme h,
      eq.symm.trans (image_face (P i) h).symm⟩
  · intro i j x
    rw [points,same,points]
    exact M.mesh.vertex_transfer (i:=i) (j:=j)
  · intro i j u v adj
    rw [points,same]
    intro a b
    have e := ((M.mesh.cell i).edges u v).mp adj
    rw [link,arc _ _ _ adj]
    exact ⟨(Cubical.edge_iff _ _ _).mpr ⟨(M.mesh.cell i).injective.ne e.1,
      M.mesh.transfer (i:=i) (j:=j) e.2 ((M.mesh.cell j).convex.segment_subset a b)⟩,rfl⟩
  · exact fun i k => (names i k).trans (image_side (P i) k).symm
  · intro x
    simp only [points]
    exact M.exact_vertices x
  · intro x y S
    rw [← M.exact_edges M.lattice.compact_union]
    constructor
    · rintro ⟨⟨i,a⟩,b⟩
      obtain ⟨e,rfl⟩ := (link i _ _ _).mp a
      exact ⟨⟨⟨i,e⟩,b⟩,rfl⟩
    · rintro ⟨⟨⟨i,e⟩,b⟩,rfl⟩
      exact ⟨⟨i,(link i _ _ _).mpr ⟨e,rfl⟩⟩,b⟩

theorem of_output (M : Output Q) : ∃ I, Nonempty (TopoTable Q M.H I) := by
  let P := fun i => Classical.choice (M.mesh.cell i).exists_planes
  let sides := fun a : Pairing.Place M.H => (P a.1).quad a.2
  have labels : FacetGeometry.Labels M.mesh sides :=
    ⟨fun i => (P i).certified.distinct,fun i S => (M.mesh.cell i).facet_iff S⟩
  let G : Geometric Q M.H := ⟨M.mesh,M.geometric.regular,sides,labels,M.geometric.caps⟩
  obtain ⟨t⟩ := Pairing.enumerate G.all_pairs
  exact ⟨t.I,realize_table (G.withTable t) P t.names⟩

theorem geometric_to_topological (s : Surface K B) (m : ∃ C, Mesh K B C) :
    TopologicalFill K B := by
  obtain ⟨C,h⟩ := m
  obtain ⟨_,Q,L⟩ := s.grid
  obtain ⟨l,_⟩ := L.index h
  obtain ⟨M,_⟩ := l.complete
  exact ⟨_,_,Q,L,M.H,of_output M⟩

theorem topological_iff_geometric (d : Domain K) (s : Surface K B) :
    TopologicalFill K B ↔ ∃ C : Finset (Set X), Mesh K B C :=
  ⟨topological_to_geometric d s,geometric_to_topological s⟩
end PolyHex.Prescribed.Unnumbered
