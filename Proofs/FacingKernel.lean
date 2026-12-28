import PlaneMatrix
import FacingPlanes

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p : X}

theorem FacingPlanes.kernel (h : FacingPlanes B p)
    (cl : IsClosed K) (reg : closure (interior K) = K) (s : Surface K B)
    (fr : p ∈ frontier K) : LocalKernel K p := by
  classical
  obtain ⟨d,g⟩ := h
  obtain ⟨_,Q,l⟩ := s.grid
  obtain ⟨U,o,m,r⟩ := Q.quads_near p
  obtain ⟨ε,a,b⟩ := Metric.isOpen_iff.mp o p m
  let I := {i : Fin B.card // p ∈ (Q.quad i).body}
  obtain ⟨i,k⟩ := (Q.skin p).mp fr
  letI : Nonempty I := ⟨⟨i,k⟩⟩
  choose M pos hi lo using fun i j : I =>
    g _ (l.all i.val) i.property _ (l.all j.val) j.property
  refine matrix_kernel cl reg fr Metric.isOpen_ball (Metric.mem_ball_self a)
    (convex_ball p ε) M pos ?_
  intro x hx
  obtain ⟨u,up,ux⟩ := r x ⟨b hx.1,hx.2⟩
  let j : I := ⟨u,up⟩
  refine ⟨j,?_,?_⟩
  · intro t
    exact convexHull_min (show range (Q.quad u).v ⊆ {z | M j t p ≤ M j t z}
      from by rintro _ ⟨q,rfl⟩; exact hi j t q) (convex_halfSpace_ge (M j t).isLinear _) ux
  intro t
  exact convexHull_min (show range (Q.quad u).v ⊆ {z | M t j z ≤ M t j p}
    from by rintro _ ⟨q,rfl⟩; exact lo t j q) (convex_halfSpace_le (M t j).isLinear _) ux

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
