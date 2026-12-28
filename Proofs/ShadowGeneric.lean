import ShadowSkin

namespace PolyHex.Prescribed.Unnumbered.PL.Winding
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

/-- Avoid intersections of distinct planes at a point. Duplicated
or coincident equations need no general-position assumption. -/
def Simple {I : Type} (L : I → X →ₗ[ℝ] ℝ) (d : I → ℝ) (x : X) : Prop :=
  ∀ i, L i x = d i → ∀ j, L j x = d j → ∀ w, L j w = d j → L i w = d i

theorem generic_point {I : Type} [Fintype I] (L : I → X →ₗ[ℝ] ℝ) (d : I → ℝ)
    (nz : ∀ i, L i ≠ 0) {D : Set X} (cl : IsClosed D) (reg : closure (interior D) = D)
    {x : X} (h : x ∈ frontier D) {U : Set X} (o : IsOpen U) (m : x ∈ U) :
    ∃ z ∈ U, z ∈ frontier D ∧ Simple L d z := by
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp o x m
  have ball : IsOpen (Metric.ball x r) := Metric.isOpen_ball
  have b : x ∈ Metric.ball x r := Metric.mem_ball_self pos
  have n := mem_closure_iff.mp (reg.symm.subset (cl.frontier_subset h)) _ ball b
  obtain ⟨u,free,bu,iu⟩ := (PlaneCut.generic_dense L d nz).exists_mem_open
    (ball.inter isOpen_interior) n
  have out : x ∈ closure Dᶜ := by rw [closure_compl]; exact h.2
  obtain ⟨v,g,bv,ev⟩ := (Decode.transverse L d free).exists_mem_open
    (ball.inter cl.isOpen_compl) (mem_closure_iff.mp out _ ball b)
  have cut : ∃ z ∈ segment ℝ u v, z ∈ frontier D := by
    by_contra no
    exact ev ((Decode.constant cl (convex_segment u v).isPreconnected
      (fun _ hz f => no ⟨_,hz,f⟩) (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)).mp
      (interior_subset iu))
  obtain ⟨z,hz,hit⟩ := cut
  exact ⟨z,sub ((convex_ball x r).segment_subset bu bv hz),hit,g z hz⟩

namespace Planes
variable {p : Apex Q} (P : Planes p) {x : X}

theorem single (simple : Simple P.L P.d x) {f j k}
    (h : x ∈ p.tile (f,j)) (n : x ∈ p.tile (f,k)) : j = k := by
  by_contra ne
  obtain ⟨w,m,e⟩ := P.distinct (f,j) k ne
  exact e (simple _ (P.flat _ _ h) _ (P.flat _ _ n) w (P.flat _ _ m))

theorem window (simple : Simple P.L P.d x) (i) (h : x ∈ p.tile i) :
    ∃ U : Set X, IsOpen U ∧ Convex ℝ U ∧ x ∈ U ∧
      (∀ w ∈ U, ∀ f, w ∈ frontier (p.cell f) → P.L i w = P.d i) ∧
      ∀ w ∈ U, ∀ f, w ∈ frontier (p.cell f) → x ∈ frontier (p.cell f) := by
  obtain ⟨D,o,_,u,r⟩ := Decode.on_one P.L P.d i (simple i (P.flat _ _ h))
  let J := {f // x ∉ frontier (p.cell f)}
  let W := (⋃ f : J, frontier (p.cell f.val))ᶜ
  have ow : IsOpen W := (isClosed_iUnion_of_finite
    (fun f : J => (isClosed_frontier : IsClosed (frontier (p.cell f.val))))).isOpen_compl
  have inW : x ∈ W := by
    intro e
    obtain ⟨f,k⟩ := mem_iUnion.mp e
    exact f.property k
  obtain ⟨b,pos,sub⟩ := Metric.isOpen_iff.mp (o.inter ow) x ⟨u,inW⟩
  refine ⟨_,Metric.isOpen_ball,convex_ball x b,Metric.mem_ball_self pos,?_,?_⟩
  · intro w m f t
    obtain ⟨j,v⟩ := p.skin f t
    exact r w (sub m).1 ⟨_,P.flat _ _ v⟩
  intro w m f t
  by_contra bad
  exact (sub m).2 (mem_iUnion.mpr ⟨⟨f,bad⟩,t⟩)

end Planes

end PolyHex.Prescribed.Unnumbered.PL.Winding
