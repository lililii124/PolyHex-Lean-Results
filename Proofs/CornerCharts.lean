import LocalCharts
import EmbeddedMesh

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads Star
open Cone (ray cone)
variable {K S T : Set X} {z w : X} {f F : X → X}

variable {B : Finset Tuple}

theorem off_corners (d : Puncturable K) (s : Surface K B) {x}
    (h : x ∈ K) (free : ∀ v ∈ B, ∀ i, v i ≠ x) : Chart K x := by
  apply local_chart d.compact h
  by_cases inside : x ∈ interior K
  · obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp isOpen_interior x inside
    have m : x ∈ Metric.ball x r := Metric.mem_ball_self pos
    exact ⟨Metric.ball x r,Metric.ball x r,Metric.isOpen_ball,m,
      Metric.isOpen_ball,subset_closure m,fun _ hy _ hz =>
        ((convex_ball x r).segment_subset hy.1 hz).trans (sub.trans interior_subset)⟩
  obtain ⟨_,Q,l⟩ := s.grid
  obtain ⟨_,t,_⟩ := WeakProof.initial d Q (fun _ => false)
  obtain ⟨_,r,_,_,_,center,_⟩ := t.insert_at x
  obtain ⟨j,hj⟩ := (r.cover x).mp h
  exact WeakProof.Refined.local_kernel (t := r) d
    ⟨j,0,center j hj,⟨subset_closure h,inside⟩,fun f i => free _ (l.all f) i⟩

theorem domain_iff_corners (d : Puncturable K) (s : Surface K B) :
    Domain K ↔ ∀ v ∈ B, ∀ i, Chart K (v i) := by
  constructor
  · intro D v a i
    have sk : v i ∈ frontier K := (s.skin _).mpr
      ⟨v,a,subset_convexHull ℝ _ (mem_range_self i)⟩
    exact D.manifold _ (d.compact.isClosed.frontier_subset sk)
  intro h
  refine ⟨d.compact,d.connected,d.solid,fun x m => ?_⟩
  by_cases hit : ∃ v ∈ B, ∃ i, v i = x
  · obtain ⟨v,a,i,rfl⟩ := hit
    exact h v a i
  push_neg at hit
  exact off_corners d s m hit

theorem embedded_corners (s : Sphere B) :
    (∃ K, Domain K ∧ Surface K B) ↔ ∀ v ∈ B, ∀ i, Chart (enclosed B) (v i) := by
  obtain ⟨d,t⟩ := s.puncturable
  rw [s.manifold_iff,← domain_iff_corners d t]
  exact ⟨fun h => ⟨d.compact,d.connected,d.solid,h⟩,Domain.manifold⟩

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
