import AffineBoundary
import BeltPlanes

namespace PolyHex.Prescribed.Unnumbered.Lift.Belt
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

namespace Layout
variable (D : Layout K B)

variable {h : X → ℝ}

theorem incident_height (ph : PanelHeights B h) (p) :
    ∃ f, Aff f ∧ ∀ j, h (D.v (panelVertex p j)) = f (D.v (panelVertex p j)) := by
  obtain ⟨f,a,b⟩ := ph _ (D.listed p)
  exact ⟨f,a,fun j => b _ ((D.member _ _).mpr ⟨j,rfl⟩)⟩

/-- Propagation over a quadrangular belt uses both open diagonals.
    The function is fixed on the end and at one vertex of the waist. -/
theorem propagate (ph : PanelHeights B h) (i) {f : X → ℝ} (u : Aff f)
    (endFace : ∀ j, h (D.v (tip i j)) = f (D.v (tip i j)))
    (seed : h (D.v (mid 0)) = f (D.v (mid 0))) :
    ∀ j, h (D.v (mid j)) = f (D.v (mid j)) := by
  have step (j) (base : h (D.v (mid j)) = f (D.v (mid j))) :
      h (D.v (mid (j+1))) = f (D.v (mid (j+1))) := by
    obtain ⟨k,t,a,b,c,d⟩ := partner i j
    obtain ⟨g,v,e⟩ := D.incident_height ph (.inr (i,j))
    obtain ⟨_,p⟩ := D.diag (.inr (i,j))
    have m := p k
    have n := p t
    rw [a,b] at m
    rw [c,d] at n
    have r := e k
    have s := e (k+2)
    have q := e t
    have w := e (t+2)
    rw [a] at r
    rw [b] at s
    rw [c] at q
    rw [d] at w
    exact s.trans (v.across u n m (q.symm.trans (endFace _))
      (w.symm.trans base) (r.symm.trans (endFace _)))
  intro j
  fin_cases j
  · exact seed
  · exact step 0 seed
  · exact step 1 (step 0 seed)
  · exact step 2 (step 1 (step 0 seed))

theorem one_belt (ph : PanelHeights B h) (i : Fin 2) :
    ∃ f, Aff f ∧ (∀ j, h (D.v (tip i j)) = f (D.v (tip i j))) ∧
      ∀ j, h (D.v (mid j)) = f (D.v (mid j)) := by
  obtain ⟨u,g,cap⟩ := D.incident_height ph (.inl i)
  obtain ⟨L,d,_,flat⟩ := D.support (.inl i)
  let z := D.v (mid 0)
  have nz : L z - d ≠ 0 := by
    intro e
    have k := (flat z (D.vertex (mid 0)).1).mp (sub_eq_zero.mp e)
    obtain ⟨j,a⟩ := (D.member _ _).mp k
    exact (by decide : ∀ i j, panelVertex (.inl i) j ≠ mid 0) i j a
  let t := (h z - u z) / (L z - d)
  let f := fun x => u x + t * (L x - d)
  have aff : Aff f := by
    refine ⟨g.1.add (continuous_const.mul ((PlaneCut.linear_continuous L).sub continuous_const)),?_⟩
    intro x y a b sum
    simp only [f,g.2 _ _ _ _ sum,map_add,map_smul,smul_eq_mul]
    linarith only [congrArg (fun k => k * (t * d)) sum]
  have side (j) : h (D.v (tip i j)) = f (D.v (tip i j)) := by
    have p := (flat _ (D.vertex (tip i j)).1).mpr ((D.member _ _).mpr ⟨j,rfl⟩)
    unfold f
    rw [p,sub_self,mul_zero,add_zero]
    exact cap j
  have first : h z = f z := by
    unfold f t
    rw [div_mul_cancel₀ _ nz,add_sub_cancel]
  exact ⟨f,aff,side,D.propagate ph i aff side first⟩

theorem rigid (ind : AffineIndependent ℝ (D.v ∘ mid)) (ph : PanelHeights B h) :
    ∃ f, Aff f ∧ ∀ x ∈ frontier K, h x = f x := by
  obtain ⟨f,a,b,c⟩ := D.one_belt ph 0
  obtain ⟨g,u,v,w⟩ := D.one_belt ph 1
  have same := a.through_four u ind (fun j => (c j).symm.trans (w j))
  subst g
  have all (j) : h (D.v j) = f (D.v j) := by
    rcases rings j with ⟨k,rfl⟩|⟨i,k,rfl⟩
    · exact c k
    fin_cases i
    · exact b k
    exact v k
  refine ⟨f,a,?_⟩
  intro x hx
  obtain ⟨t,r,m⟩ := (D.input.2.1.skin _).mp hx
  obtain ⟨p,rfl⟩ := (D.faces _).mp r
  obtain ⟨l,h₁,h₂⟩ := ph _ (D.listed p)
  refine (h₂ x m).trans (h₁.agree_hull a (S := range (D.face p)) ?_ x m)
  rintro _ ⟨k,rfl⟩
  exact (h₂ _ (subset_convexHull _ _ (mem_range_self k))).symm.trans (all _)

end Layout

end PolyHex.Prescribed.Unnumbered.Lift.Belt
