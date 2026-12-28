import CoherentEnds
import BandFaces

namespace PolyHex.Prescribed.Unnumbered.Lift.Coherent
open Set Cubical BoundaryQuads Filter Topology
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h : X → ℝ}
variable (m : Mesh K B C) (r : Coherent K C h) (neg : ∀ x ∈ K, h x < 0)

include neg in
theorem wall_proper {S : Set X} (f : Facet K S) (cv : Convex ℝ (slab K h)) :
    Proper4 (slab K h) (slab S h) := by
  obtain ⟨x,hx⟩ := f.1.1
  have sub := f.1.2.2.2.1
  have inc : slab S h ⊆ slab K h := fun _ z => ⟨sub z.1,z.2⟩
  refine ⟨⟨(x,0),hx,(neg x (sub hx)).le,le_rfl⟩,?_,?_,inc,?_⟩
  · intro e
    apply f.1.2.1
    exact Subset.antisymm sub fun y hy =>
      (show (y,0) ∈ slab S h from e.symm.subset (free_endpoints neg hy).1).1
  · intro p hp q hq a t ha ht sum
    exact ⟨f.1.2.2.1 hp.1 hq.1 ha ht sum,(cv (inc hp) (inc hq) ha ht sum).2⟩
  · rintro p hp q hq _ hit ⟨a,t,ha,ht,sum,rfl⟩
    have e := f.1.2.2.2.2 hp.1 hq.1 hit.1 ⟨a,t,ha,ht,sum,rfl⟩
    exact ⟨⟨e.1,hp.2⟩,⟨e.2,hq.2⟩⟩

include m r neg in
theorem wall_cube (s : Surface K B) {v : Tuple} (hv : v ∈ B) :
    Nonempty (Poset4 (slab (body v) h) ≃o FacePoset CubeExample.cube) := by
  obtain ⟨⟨A,a,fac⟩,_⟩ := (m.skin _).mpr ⟨v,hv,rfl⟩
  have sub : body v ⊆ A := fac.1.2.2.2.1
  obtain ⟨l,aff,_,eq⟩ := r.supports A a
  have on_v (x) (hx : x ∈ body v) : h x = l x := (eq.symm.subset (sub hx)).2
  let b : Band (body v) := ⟨l,fun _ => 0,aff,zero_aff,fun x hx =>
    (on_v x hx).symm.trans_lt (neg x (within m a (sub hx)))⟩
  have one : Aff (fun _ => 1) :=
    ⟨continuous_const,fun x y i j sum => by rw [mul_one,mul_one,sum]⟩
  let c : Band (body v) := ⟨fun _ => 0,fun _ => 1,zero_aff,one,fun _ _ => zero_lt_one⟩
  have wall : slab (body v) h = b.strip := by
    ext z
    change (z.1 ∈ body v ∧ h z.1 ≤ z.2 ∧ z.2 ≤ 0) ↔
      (z.1 ∈ body v ∧ l z.1 ≤ z.2 ∧ z.2 ≤ 0)
    exact and_congr_right fun m => by rw [on_v _ m]
  rw [wall]
  obtain ⟨j⟩ := Prism.quad_iso (s.strict _ hv)
  exact ⟨(b.faces c fac.1.2.2.1).trans j⟩

end PolyHex.Prescribed.Unnumbered.Lift.Coherent
