import EdgeTransfer
import CompactCone
import BallChart

namespace PolyHex.Prescribed.Unnumbered.PL
open Set Cubical BoundaryQuads
variable {B : Finset Tuple}

/-- The count uses only the prescribed panels and their canonical
enclosure. No three-manifold or star-shapedness witness is supplied. -/
theorem Sphere.few_kernel (s : Sphere B) (h : reflexCount (enclosed B) B ≤ 1) :
    HasKernel (enclosed B) :=
  EdgeProof.one_reflex_kernel s.puncturable.1 s.puncturable.2 h

theorem Sphere.kernel_domain (s : Sphere B) (h : HasKernel (enclosed B)) :
    Domain (enclosed B) := by
  have d := s.puncturable.1
  exact ⟨d.compact,d.connected,d.solid,Neighborhood.charts_kernel d.compact h⟩

theorem Sphere.kernel_extension (s : Sphere B) (h : HasKernel (enclosed B)) :
    Extension B := by
  obtain ⟨z,r,_⟩ := Star.of_kernel (s.kernel_domain h) h
  have e : frontier (enclosed B) = carrier B := Set.ext fun x => s.puncturable.2.skin x
  rw [e] at r
  exact Star.extension s r

theorem Sphere.extension_ball (s : Sphere B) (h : Extension B) : Ball (enclosed B) := by
  obtain ⟨K,p,f⟩ := cube_chart_iff.mp (chart_of_extension h)
  rw [s.enclosed_eq p.domain.compact p.domain.solid f]
  exact p

theorem Sphere.few_ball (s : Sphere B) (h : reflexCount (enclosed B) B ≤ 1) :
    Extension B ∧ Domain (enclosed B) ∧ Surface (enclosed B) B ∧ Ball (enclosed B) := by
  have k := s.few_kernel h
  have e := s.kernel_extension k
  exact ⟨e,s.kernel_domain k,s.puncturable.2,s.extension_ball e⟩

theorem Sphere.convex_iff (s : Sphere B) :
    Convex ℝ (enclosed B) ↔ reflexCount (enclosed B) B = 0 :=
  (EdgeProof.reflex_zero_iff_convex s.puncturable.1 s.puncturable.2).symm

theorem Sphere.few_tets (s : Sphere B) (h : reflexCount (enclosed B) B ≤ 1)
    (δ : Tuple → Bool) :
    ∃ T, Triangulation (enclosed B) B δ T ∧ T.card = 2 * B.card :=
  one_reflex_tets (s.kernel_domain (s.few_kernel h)) s.puncturable.2 h δ

theorem sphere_cubification_few (s : Sphere B) (h : reflexCount (enclosed B) B ≤ 1)
    (e : B.card % 2 = 0) :
    ∃ K, Domain K ∧ Surface K B ∧ Ball K ∧
      ∃ C, Mesh K B C ∧ C.card = 16108 * B.card := by
  obtain ⟨_,d,t,b⟩ := s.few_ball h
  exact ⟨_,d,t,b,one_reflex_hex d t h e⟩

theorem Sphere.few_example :
    ∃ B, Sphere B ∧ B.card = 6 ∧ reflexCount (enclosed B) B = 0 := by
  obtain ⟨B,⟨g,_,_⟩,_,card⟩ := cube40_example
  have eq : carrier B = frontier CubeExample.cube := Set.ext fun x => (g.skin x).symm
  have s : Sphere B := by
    refine ⟨g.strict,g.meet,g.twice,?_⟩
    rw [eq]
    exact ⟨id,id,continuousOn_id,continuousOn_id,mapsTo_id _,mapsTo_id _,
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩,skin_affine g,skin_affine g⟩
  refine ⟨B,s,card,s.convex_iff.mp ?_⟩
  rw [s.enclosed_eq CubeExample.domain.compact CubeExample.domain.solid eq.symm]
  exact CubeExample.cube_convex

end PolyHex.Prescribed.Unnumbered.PL
