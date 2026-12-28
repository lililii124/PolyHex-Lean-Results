import CellIncidences
import HingeCount

namespace PolyHex.Prescribed.Unnumbered.Incidences
open Set Cubical BoundaryQuads Pairing
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {F q H : ℕ} {Q : Grid K F q} (G : Geometric Q H)

def Complete : Prop := ∀ i j, i ≠ j →
  Facet (G.mesh.cell i).body ((G.mesh.cell i).body ∩ (G.mesh.cell j).body)

theorem complete_of_tight (tight : 7 * H = F + H * H) : Complete G := by
  classical
  obtain ⟨key,inj,tag,diag⟩ := labeling G
  have onto := ((Fintype.bijective_iff_injective_and_card key).mpr ⟨inj,by
    simp only [Place,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega⟩).2
  intro i j d
  obtain ⟨p|k,e⟩ := onto (.inr (i,j))
  · have h := tag p
    rw [e] at h
    have f := G.labels.facet p
    rw [h.1,h.2.2] at f
    exact f
  · rw [diag] at e
    have t := Sum.inr.inj e
    exact (d ((congrArg Prod.fst t).symm.trans (congrArg Prod.snd t))).elim

abbrev part (i : Fin H) := (G.mesh.cell i).body

theorem neighbor_inj {i j k : Fin H} (u : i ≠ j) (v : i ≠ k)
    (f : Facet (part G i) (part G i ∩ part G j))
    (e : part G i ∩ part G j = part G i ∩ part G k) : j = k := by
  obtain ⟨r,a⟩ := (G.labels.listed _ _).mp f
  let g := G.side (i,r)
  obtain ⟨z,s,t⟩ := g.diagonals
  obtain ⟨_,nz,_,pos,neg⟩ := QuadWedge.wedge g z s t
  have hit := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 s
  exact FacetGeometry.neighbor_unique G.regular nz pos neg hit
    (a.subset.trans inter_subset_left) (a.subset.trans inter_subset_right)
    ((a.trans e).subset.trans inter_subset_right) u v

open HexSupport CubeExample

theorem common_corner {p : Corner → X} (P : Planes p) {f g : Fin 6} {x}
    (u : x ∈ sideBody p f) (v : x ∈ sideBody p g) :
    ∃ w, On f w ∧ On g w := by
  have eq := PyramidFaces.generated_by_vertices
    ((side_convex p f).inter (side_convex p g)) ((P.side_extreme f).inter (P.side_extreme g))
  have ne : (range p ∩ (sideBody p f ∩ sideBody p g)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,convexHull_empty] at eq
    exact (show x ∈ (∅ : Set X) from eq.subset ⟨u,v⟩).elim
  obtain ⟨_,⟨w,rfl⟩,a,b⟩ := ne
  exact ⟨w,(P.side_iff _ _).mp a,(P.side_iff _ _).mp b⟩

theorem one_axis : ∀ f g, axis f = axis g → ∀ u, On f u → On g u → f = g := by decide

theorem two_axes : ∀ f g, axis f ≠ axis g → ∃ u, On f u ∧ On g u := by decide

set_option maxHeartbeats 4000000 in
theorem three_axes : ∀ f g h, axis f ≠ axis g → axis f ≠ axis h → axis g ≠ axis h →
    ∃ u, On f u ∧ On g u ∧ On h u := by decide

theorem single_opposite : ∀ f g h, axis f = axis g → axis f = axis h →
    f ≠ g → f ≠ h → g = h := by decide

def Meet (i j k : Fin H) : Prop := ∃ x, x ∈ part G i ∧ x ∈ part G j ∧ x ∈ part G k

theorem axis_hit {i j k : Fin H} {f g}
    (a : sideBody (G.mesh.cell i).corner f = part G i ∩ part G j)
    (b : sideBody (G.mesh.cell i).corner g = part G i ∩ part G k)
    (different : f ≠ g) : Meet G i j k ↔ axis f ≠ axis g := by
  obtain ⟨P⟩ := (G.mesh.cell i).exists_planes
  constructor
  · rintro ⟨x,u,v,w⟩ e
    obtain ⟨t,m,n⟩ := common_corner P (a.symm.subset ⟨u,v⟩) (b.symm.subset ⟨u,w⟩)
    exact different (one_axis f g e t m n)
  · intro e
    obtain ⟨t,m,n⟩ := two_axes _ _ e
    have u := a.subset ((P.side_iff f t).mpr m)
    exact ⟨_,u.1,u.2,(b.subset ((P.side_iff g t).mpr n)).2⟩

end PolyHex.Prescribed.Unnumbered.Incidences
