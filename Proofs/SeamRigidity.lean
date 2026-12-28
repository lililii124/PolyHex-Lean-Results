import LooseBelt
import ForcedFacets

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {h : X → ℝ}

namespace Belt.Strip
variable (D : Strip K B)

theorem off_end (L : X →ₗ[ℝ] ℝ) (n : L ≠ 0) (d : ℝ) :
    ∃ k, L (D.v (mid k)) - d ≠ 0 := by
  by_contra! no
  have a : Aff (fun x => L x - d) := by
    refine ⟨(PlaneCut.linear_continuous L).sub continuous_const,?_⟩
    intro x y i j sum
    simp only [map_add,map_smul,smul_eq_mul]
    linarith only [congrArg (fun r => r * d) sum]
  have eq := a.through_four zero_aff D.warp no
  have z := congrFun eq 0
  simp only [map_zero,zero_sub,neg_eq_zero] at z
  apply n
  apply LinearMap.ext
  intro x
  simpa only [z,sub_zero,LinearMap.zero_apply] using congrFun eq x

theorem one_belt (ph : PanelHeights B h) (i : Fin 2) :
    ∃ f, Aff f ∧ (∀ j, h (D.v (tip i j)) = f (D.v (tip i j))) ∧
      ∀ j, h (D.v (mid j)) = f (D.v (mid j)) := by
  obtain ⟨u,g,cap⟩ := D.incident_height ph (.inl i)
  obtain ⟨q,eq⟩ := D.quad (.inl i)
  obtain ⟨x,hx,hy⟩ := q.diagonals
  obtain ⟨L,n,flat,_⟩ := QuadWedge.wedge q x hx hy
  let d := L x
  have cap_plane (j) : L (D.v (tip i j)) = d := by
    have a : D.v (tip i j) ∈ q.body := by
      apply subset_convexHull
      rw [eq]
      exact D.locate (.inl i) j
    exact sub_eq_zero.mp ((map_sub L _ _).symm.trans (flat _ a))
  obtain ⟨k,nz⟩ := D.off_end L n d
  let z := D.v (mid k)
  let t := (h z - u z) / (L z - d)
  let f := fun x => u x + t * (L x - d)
  have aff : Aff f := by
    refine ⟨g.1.add (continuous_const.mul ((PlaneCut.linear_continuous L).sub continuous_const)),?_⟩
    intro x y a b sum
    simp only [f,g.2 _ _ _ _ sum,map_add,map_smul,smul_eq_mul]
    linarith only [congrArg (fun k => k * (t * d)) sum]
  have side (j) : h (D.v (tip i j)) = f (D.v (tip i j)) := by
    have p := cap_plane j
    unfold f
    rw [p,sub_self,mul_zero,add_zero]
    exact cap j
  have first : h z = f z := by
    unfold f t
    rw [div_mul_cancel₀ _ nz,add_sub_cancel]
  exact ⟨f,aff,side,D.propagate ph i aff side k first⟩

include D in
theorem rigid (ph : PanelHeights B h) :
    ∃ f, Aff f ∧ ∀ x ∈ frontier K, h x = f x := by
  obtain ⟨f,a,b,c⟩ := D.one_belt ph 0
  obtain ⟨g,u,v,w⟩ := D.one_belt ph 1
  have same := a.through_four u D.warp (fun j => (c j).symm.trans (w j))
  subst g
  have all (j) : h (D.v j) = f (D.v j) := by
    rcases rings j with ⟨k,rfl⟩|⟨i,k,rfl⟩
    · exact c k
    fin_cases i
    · exact b k
    exact v k
  refine ⟨f,a,?_⟩
  intro x hx
  obtain ⟨t,r,m⟩ := (D.surf.skin _).mp hx
  obtain ⟨p,rfl⟩ := (D.faces _).mp r
  obtain ⟨l,h₁,h₂⟩ := ph _ (D.listed p)
  refine (h₂ x m).trans (h₁.agree_hull a (S := range (D.face p)) ?_ x m)
  rintro _ ⟨k,rfl⟩
  exact (h₂ _ (subset_convexHull _ _ (mem_range_self k))).symm.trans (all _)

end Belt.Strip

/-- Warping alone forces the affine boundary restriction. This part
does not need convexity of the solid or supporting end panels. -/
theorem seam_rigid (s : Surface K B) (p : WarpedBicuboid B)
    (u : PanelHeights B h) : ∃ f, Aff f ∧ ∀ x ∈ frontier K, h x = f x := by
  obtain ⟨v,⟨_,r,list⟩,a⟩ := p
  let D : Belt.Strip K B := ⟨s,v,r,list,a⟩
  exact D.rigid u

theorem warped_coherent_input (d : Domain K) (s : Surface K B) (p : WarpedBicuboid B)
    (m : Mesh K B C) (r : Coherent K C h) :
    Admissible K B ∧ 10 ≤ C.card ∧ ∃ f, Aff f ∧ RegularLift K C (fun x => h x - f x) := by
  obtain ⟨f,u,z⟩ := seam_rigid s p (r.panels m)
  have w := r.normalize u z
  obtain ⟨v,b,_⟩ := p
  have ten := bicuboid_card (B:=B) ⟨v,b⟩
  exact ⟨w.input d s m,ten ▸ w.count d s m (by omega),f,u,w⟩

end PolyHex.Prescribed.Unnumbered.Lift
