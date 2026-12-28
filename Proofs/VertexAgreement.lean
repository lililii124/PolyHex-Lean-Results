import VertexLinks
import VertexChart

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {A D : ↥C} {x : X}

def group (P : ↥C → Prop) := {y | ∃ U : ↥C, P U ∧ y ∈ U.val}

theorem group_closed (m : Mesh K B C) (P : ↥C → Prop) : IsClosed (group P) := by
  have eq : group P = ⋃ U : {U : ↥C // P U}, U.val.val := by
    ext y
    rw [mem_iUnion]
    exact ⟨fun ⟨U,p,h⟩ => ⟨⟨U,p⟩,h⟩,fun ⟨U,h⟩ => ⟨U.val,U.property,h⟩⟩
  rw [eq]
  exact isClosed_iUnion_of_finite (fun U => (m.compact _ U.val.property).isClosed)

theorem incident_step (d : Domain K) (s : Surface K B) (m : Mesh K B C)
    (P : ↥C → Prop)
    (step : ∀ U V : ↥C, Neighbors U V → x ∈ U.val → x ∈ V.val → P U → P V)
    (a : x ∈ A.val) (b : x ∈ D.val) (p : P A) : P D := by
  by_contra n
  obtain ⟨W,o,xw,sub⟩ := local_cover m x
  obtain ⟨_,Q,_⟩ := s.grid
  obtain ⟨R,T,u,xr,inc,t,connected⟩ := chart_away d (within m A.property a) o xw
    (finite_exceptions d Q)
  let N := fun U => ¬ P U
  have cover : T ⊆ group P ∪ group N := by
    intro y hy
    obtain ⟨U,h,k⟩ := (m.cover _).mp (t hy).1.2
    by_cases q : P ⟨U,h⟩
    · exact Or.inl ⟨⟨U,h⟩,q,k⟩
    · exact Or.inr ⟨⟨U,h⟩,q,k⟩
  have touch (L : ↥C → Prop) (U : ↥C) (g : L U) (r : x ∈ U.val) :
      (T ∩ group L).Nonempty := by
    have reg := Residue.regular_convex (m.compact _ U.property).isClosed
      (m.convex _ U.property) (m.full U.property)
    have hit := mem_closure_iff.mp (reg.symm.subset r) R u xr
    obtain ⟨y,ne,yr,yi⟩ := (Thin.dense (Thin.singleton (a := x))).exists_mem_open
      (u.inter isOpen_interior) hit
    have yu := interior_subset yi
    exact ⟨y,inc ⟨⟨yr,within m U.property yu⟩,ne⟩,U,g,yu⟩
  obtain ⟨z,zt,⟨U,h,i⟩,V,k,j⟩ := isPreconnected_closed_iff.mp connected (group P) (group N)
    (group_closed m P) (group_closed m N) cover (touch P A p a) (touch N D n b)
  have zk := (t zt).1.2
  have loc : LocalKernel K z := by_contra fun fail => (t zt).2 ⟨zk,fail⟩
  exact k ((local_owner m o sub (t zt).1.1 loc P step i j).mp h)

theorem incident_chain (d : Domain K) (s : Surface K B) (m : Mesh K B C)
    (a : x ∈ A.val) (b : x ∈ D.val) :
    Relation.ReflTransGen (fun U V : ↥C => Neighbors U V ∧ x ∈ U.val ∧ x ∈ V.val) A D :=
  incident_step d s m
    (Relation.ReflTransGen (fun U V : ↥C => Neighbors U V ∧ x ∈ U.val ∧ x ∈ V.val) A)
    (fun _ _ e u v path => path.tail ⟨e,u,v⟩) a b .refl

end PolyHex.Prescribed.Unnumbered.Lift.Across
