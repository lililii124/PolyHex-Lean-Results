import ShadowCross

namespace PolyHex.Prescribed.Unnumbered.PL.Winding
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

namespace Planes
variable {p : Apex Q} (P : Planes p) {x : X}

theorem backward (simple : Simple P.L P.d x) (h : x ∈ frontier K) :
    x ∈ frontier p.region := by
  obtain ⟨f,a⟩ := (Q.skin x).mp h
  let i := (f,(none : Slot))
  have t : x ∈ p.tile i := a
  obtain ⟨U,o,c,m,flat,near⟩ := P.window simple i t
  have d := p.domain f
  have xfr := p.outer f none t
  have inn : x ∈ closure (interior (p.cell f)) :=
    d.solid.symm.subset (d.compact.isClosed.frontier_subset xfr)
  have out : x ∈ closure (p.cell f)ᶜ := by rw [closure_compl]; exact xfr.2
  by_contra no
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp (o.inter isClosed_frontier.isOpen_compl) x ⟨m,no⟩
  have v : IsOpen (Metric.ball x r) := Metric.isOpen_ball
  have mid : x ∈ Metric.ball x r := Metric.mem_ball_self pos
  obtain ⟨y,hy,b,s⟩ := Decode.off_in isOpen_interior v mid inn (P.nz i) (P.d i)
  obtain ⟨z,hz,e,w⟩ := Decode.off_in d.compact.isClosed.isOpen_compl v mid out (P.nz i) (P.d i)
  have yU := (sub b).1
  have zU := (sub e).1
  have ne : ¬ (P.L i y < P.d i ↔ P.L i z < P.d i) := fun k =>
    w (((Decode.sides o c m d xfr (P.nz i) (P.d i) (fun u l => flat u l f)
      yU zU hy hz).mpr k).mp (interior_subset s))
  have jump := P.switch simple t o c m flat near yU zU hy hz
  rw [if_neg ne,bit_of h] at jump
  have same := Decode.constant p.compact.isClosed (convex_ball x r).isPreconnected
    (fun _ k => (sub k).2) b e
  rw [p.inside (fun g a => hy (flat y yU g a)),p.inside (fun g a => hz (flat z zU g a))] at same
  exact opposite_pair.mp jump ((by decide : ∀ u v : ZMod 2, (u = 1 ↔ v = 1) → u = v) _ _ same)

theorem dense_base (f) (h : x ∈ (Q.quad f).body) {U : Set X}
    (o : IsOpen U) (m : x ∈ U) :
    ∃ z ∈ U, z ∈ frontier K ∧ Simple P.L P.d z := by
  let diag : Fin F → Bool := fun _ => false
  let y := Q.diagPoint diag f
  have n := Q.diag_body diag f
  obtain ⟨w,k,line⟩ := FacetGeometry.near_point o m y
  have b := (Q.quad f).convex.openSegment_subset h n line
  let V := (⋃ j : Fin 4, p.tile (f,some j))ᶜ
  have v : IsOpen V := (isClosed_iUnion_of_finite
    (fun j => p.tile_closed (f,some j))).isOpen_compl
  have r : w ∈ V := by
    intro mem
    obtain ⟨j,a⟩ := mem_iUnion.mp mem
    have e := (p.trace f j).subset ⟨a,b⟩
    have ex := (Q.quad f).sides j
    rw [← Q.face_edge_eq f j] at ex
    exact Q.diag_off_edges diag f _ (ex.2 h n e line).2
  have d := p.domain f
  obtain ⟨z,sz,g,s⟩ := generic_point P.L P.d P.nz d.compact.isClosed d.solid
    (p.outer f none b) (o.inter v) ⟨k,r⟩
  obtain ⟨_|j,u⟩ := p.skin f g
  · exact ⟨z,sz.1,(Q.skin z).mpr ⟨f,u⟩,s⟩
  exact (sz.2 (mem_iUnion.mpr ⟨j,u⟩)).elim

include P in
theorem exact_skin : frontier p.region = frontier K := by
  apply Subset.antisymm
  · intro x h
    by_contra no
    obtain ⟨z,m,g,s⟩ := generic_point P.L P.d P.nz p.compact.isClosed p.regular
      h isClosed_frontier.isOpen_compl no
    exact m (P.forward s g)
  intro x h
  by_contra no
  obtain ⟨f,a⟩ := (Q.skin x).mp h
  obtain ⟨z,m,g,s⟩ := P.dense_base f a isClosed_frontier.isOpen_compl no
  exact m (P.backward s g)

end Planes

end PolyHex.Prescribed.Unnumbered.PL.Winding
