import BoundarySpec
import PeakSideFacets
import HexFrontier
namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

/-- One compatible cone, used locally on one base at a time.  The distinctness
of apices required by the general routing library is only used on singletons. -/
structure Fan (Q : Grid K F q) where
  z : X
  inside : z ∈ K
  visible : Cone.Visible K z
  rational : RationalPoint z
  tri : Compatible Q (fun _ => false) (2*F)
  local_peak : ∀ f, Peaks tri {f} (fun _ => z)

theorem fan (d : Domain K) (ker : HasKernel K) (Q : Grid K F q) : Nonempty (Fan Q) := by
  obtain ⟨W,o,ne,sub,vis⟩ := ker
  obtain ⟨z,hz,hq⟩ := PolyHex.Rational.open_choice o ne
  let diag : Fin F → Bool := fun _ => false
  let e := triangleNumbering F
  let v := fun i => halfTriple (Q.quad (e i).1) (diag (e i).1) (e i).2
  have hull (i) : Tri (v i) = Q.triangle diag (e i) :=
    half_hull (Q.quad (e i).1) (diag (e i).1) (e i).2
  have diff : Function.Injective (fun i => Tri (v i)) := by
    intro i j h
    exact e.injective (Q.triangle_injective diag ((hull i).symm.trans (h.trans (hull j))))
  have meet (i j) : IsExtreme ℝ (Tri (v i)) (Tri (v i) ∩ Tri (v j)) := by
    rw [hull,hull]
    exact Q.triangle_contact diag _ _
  have skin (x) : x ∈ frontier K ↔ ∃ i, x ∈ Tri (v i) := by
    rw [Q.triangle_skin diag x]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨e.symm j,by rw [hull,e.apply_symm_apply]; exact hj⟩
    · rintro ⟨i,hi⟩
      rw [hull] at hi
      exact ⟨_,hi⟩
  have prescribed (S) : (∃ i, S = Tri (v i)) ↔
      ∃ f b, S = halfQuad (Q.quad f) (diag f) b := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(e i).1,(e i).2,hull i⟩
    · rintro ⟨f,b,rfl⟩
      refine ⟨e.symm (f,b),?_⟩
      rw [hull,e.apply_symm_apply]
      rfl
  obtain ⟨t,eq⟩ := cone_grid d Q diag v (fun _ => half_independent _ _ _)
    diff meet skin prescribed z (sub hz) (vis z hz)
  refine ⟨⟨z,sub hz,vis z hz,hq,t,fun f => ⟨fun _ _ => Cone.center_interior (sub hz) (vis z hz),
    fun _ _ => hq,?_,?_⟩⟩⟩
  · intro x hx y hy _
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  · intro i _ b
    refine ⟨e.symm (i,b),?_⟩
    rw [eq,PyramidFaces.tet_eq]
    change peak z (Tri (v _)) = peak z (Q.triangle diag (i,b))
    rw [hull,e.apply_symm_apply]

namespace Fan
variable (p : Fan Q)

def body (i : Fin F) := peak p.z (Q.quad i).body
def side (i : Fin F) (j : Fin 4) := peak p.z (Q.edge (Q.face_edge i j))

theorem total (d : Domain K) :
    (⋃ i, p.body i) = K ∧ (∀ i, p.body i ∩ frontier K = (Q.quad i).body) ∧
    ∀ i j, p.body i ∩ p.body j = peak p.z ((Q.quad i).body ∩ (Q.quad j).body) := by
  have skin : (⋃ i, (Q.quad i).body) = frontier K := by
    ext x
    exact mem_iUnion.trans (Q.skin x).symm
  obtain ⟨cover,_,trace,meet⟩ := Cone.convex_coning (fun i => (Q.quad i).body)
    d.compact.isClosed d.compact.isBounded p.inside p.visible skin
    (fun i => (finite_range (Q.quad i).v).isCompact_convexHull.isClosed) (fun i => (Q.quad i).convex)
  exact ⟨cover,trace,meet⟩

theorem full (i) : (interior (p.body i)).Nonempty :=
  (p.local_peak i).full (mem_singleton i)

theorem compact (i) : IsCompact (p.body i) := by
  rw [body,peak,Quad.body,PyramidFaces.insert_hull]
  exact ((finite_range _).insert _).isCompact_convexHull

theorem cv (i) : Convex ℝ (p.body i) := convex_convexHull ℝ _

theorem as_side (i j) : p.side i j = (p.local_peak i).side i j := by
  rw [side,Q.face_edge_eq]
  rfl

theorem triangle (i j) : Tri ![p.z,(Q.quad i).v j,(Q.quad i).v (j+1)] = p.side i j := by
  rw [as_side]
  exact (p.local_peak i).side_hull i j

theorem facet_iff (i S) : Facet (p.body i) S ↔
    S = (Q.quad i).body ∨ ∃ j, S = p.side i j := by
  simp_rw [as_side]
  exact (p.local_peak i).facet_iff (mem_singleton i) _

theorem common (d : Domain K) {i j} (ne : i ≠ j) {a b}
    (edge : Q.face_edge i a = Q.face_edge j b) :
    p.body i ∩ p.body j = p.side i a ∧ p.side i a = p.side j b := by
  have eq : (Q.quad i).body ∩ (Q.quad j).body = Q.edge (Q.face_edge i a) := by
    have sub : Q.edge (Q.face_edge i a) ⊆ (Q.quad i).body ∩ (Q.quad j).body := by
      apply subset_inter
      · rw [Q.face_edge_eq];exact ((Q.quad i).sides a).1
      · rw [edge,Q.face_edge_eq];exact ((Q.quad j).sides b).1
    have proper : ¬ (Q.quad i).body ⊆ (Q.quad i).body ∩ (Q.quad j).body := by
      intro incl
      have rev := Q.meet j i
      rw [inter_eq_self_of_subset_right (incl.trans inter_subset_right)] at rev
      exact ne (Q.unique (Quad.rigid rev))
    obtain ⟨k,t⟩ := (Q.quad i).extreme_in_side
      ((Q.quad i).convex.inter (Q.quad j).convex) (Q.meet i j) proper
    rw [← Q.face_edge_eq] at t
    have same : a = k := by
      by_contra bad
      have no := Q.edge_open_disjoint (fun e => bad (Q.distinct i e))
      let e := Q.edges (Q.face_edge i a)
      have between : (1/2:ℝ) • e.1 + (1/2:ℝ) • e.2 ∈ openSegment ℝ e.1 e.2 :=
        ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩
      exact Set.disjoint_left.mp no between ((sub.trans t) (openSegment_subset_segment ℝ _ _ between))
    exact Subset.antisymm (same.symm ▸ t) sub
  rw [(p.total d).2.2,eq,side,side,edge]
  exact ⟨rfl,rfl⟩

end Fan
end PolyHex.Prescribed.Unnumbered.Pairing
