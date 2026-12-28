import CompactCycles

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
open CubeExample (cube)
variable {K : Set X} {B : Finset Tuple}

theorem carrier_compact (B : Finset Tuple) : IsCompact (carrier B) := by
  have e : carrier B = ⋃ v : ↥B, body v.val := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨v,h,m⟩ => ⟨⟨v,h⟩,m⟩,fun ⟨v,m⟩ => ⟨_,v.property,m⟩⟩
  rw [e]
  exact isCompact_iUnion (fun v => (finite_range v.val).isCompact_convexHull)

theorem Sphere.thin (s : Sphere B) : interior (carrier B) = ∅ := by
  choose n nz eq using fun v : ↥B => (s.strict _ v.property).1
  have dense := PlaneCut.generic_dense n (fun v => n v (v.val 0)) nz
  apply not_nonempty_iff_eq_empty.mp
  intro ne
  obtain ⟨x,away,hx⟩ := dense.exists_mem_open isOpen_interior ne
  obtain ⟨v,h,m⟩ := interior_subset hx
  let a : ↥B := ⟨v,h⟩
  have sub : range v ⊆ {y | n a y = n a (a.val 0)} := by
    rintro _ ⟨i,rfl⟩
    exact eq a i
  exact away a (convexHull_min sub (convex_hyperplane (n a).isLinear _) m)

theorem Sphere.skin (s : Sphere B) : frontier (carrier B) = carrier B := by
  rw [frontier,(carrier_compact B).isClosed.closure_eq,s.thin,diff_empty]

theorem Sphere.surface (s : Sphere B) : Surface (carrier B) B := by
  refine ⟨s.strict,s.meet,s.twice,fun x => ?_⟩
  rw [s.skin]
  rfl

theorem iso_home {S T : Set X} (h : PLIso S T) : Nonempty (↥S ≃ₜ ↥T) := by
  obtain ⟨f,g,cf,cg,ff,gg,inv,_⟩ := h
  exact ⟨{
    toFun := fun x => ⟨f x,ff x.property⟩
    invFun := fun y => ⟨g y,gg y.property⟩
    left_inv := fun x => Subtype.ext (inv.1 x.property)
    right_inv := fun y => Subtype.ext (inv.2 y.property)
    continuous_toFun := cf.restrict_mapsTo ff
    continuous_invFun := cg.restrict_mapsTo gg }⟩

theorem Sphere.home (s : Sphere B) :
    Nonempty (↥(frontier (carrier B)) ≃ₜ ↥(Metric.sphere (0 : X) 1)) := by
  rw [s.skin]
  obtain ⟨f⟩ := iso_home s.piecewise
  obtain ⟨u⟩ := Radial.kernel_sphere CubeExample.domain
    (convex_kernel CubeExample.domain CubeExample.cube_convex)
  exact ⟨f.symm.trans u⟩

end PolyHex.Prescribed.Unnumbered.PL
