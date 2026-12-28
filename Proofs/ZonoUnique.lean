import ZonoBoundary

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ} (D : Data n) {x : X}

theorem recover (f : Triple n) (u t : Params n)
    (a : ∀ j, j ∉ range f → t j = u j) (e : D.point t = D.point u) : t = u := by
  let v : X := fun i => t (f i) - u (f i)
  have r : t = u + vary f v := by
    ext j
    rw [Pi.add_apply]
    by_cases h : j ∈ range f
    · obtain ⟨i,rfl⟩ := h
      rw [vary_in]
      dsimp only [v]
      ring
    rw [vary_out _ _ h,add_zero,a j h]
  have m : D.axes f v = 0 := by
    rw [r,D.point_vary] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  have k : v = 0 := (D.axes f).injective (m.trans (map_zero _).symm)
  ext j
  by_cases h : j ∈ range f
  · obtain ⟨i,rfl⟩ := h
    exact sub_eq_zero.mp (congrFun k i)
  exact a j h

theorem boundary_unique {B : Finset Tuple} (a : Admissible D.solid B)
    (fr : x ∈ frontier D.solid) {t u : Params n} (b : bounds t) (c : bounds u)
    (e : D.point t = x) (g : D.point u = x) : t = u := by
  obtain ⟨P,nz,p⟩ := D.support_at a.2.2.1 a.1.connected.nonempty a.1.solid fr
  obtain ⟨f,h⟩ := D.zeros_in_triple nz
  refine D.recover f u t ?_ (e.trans g.symm)
  intro j k
  have u' : P (D.edge j) ≠ 0 := fun r => k (h _ r)
  exact (D.fixed t b (by rw [e]; exact p) j u').trans
    (D.fixed u c (by rw [g]; exact p) j u').symm

theorem level_aff (w : Params n) (L : Form) : Aff (D.level w L) := by
  refine ⟨(L.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).sub
    continuous_const,?_⟩
  intro x y a b sum
  simp only [level,map_sub,map_add,map_smul,smul_eq_mul]
  linarith only [congrArg (fun t => t * L D.origin) sum,
    congrArg (fun t => t * (∑ j, max (D.gain w L j) 0)) sum]

theorem witness_mem {w : Params n} (g : D.generic w) {f : Triple n} (t : Params n)
    (m : bounds t) (e : D.point t = x) (r : price w t = D.level w (D.plane w f) x) :
    x ∈ D.region w f := by
  refine D.best_mem g ⟨t,m,e⟩ ?_
  intro u
  rw [← r,← e]
  exact D.level_le _ _ _ m

theorem frontier_extreme {B : Finset Tuple} (a : Admissible D.solid B)
    {w : Params n} (g : D.generic w) (f : Triple n)
    {y z : X} (hy : y ∈ D.solid) (hz : z ∈ D.solid) (fr : x ∈ frontier D.solid)
    (m : x ∈ D.region w f) (s : x ∈ openSegment ℝ y z) :
    y ∈ D.region w f ∧ z ∈ D.region w f := by
  obtain ⟨t,b,rfl⟩ := hy
  obtain ⟨u,c,rfl⟩ := hz
  obtain ⟨p,q,hp,hq,e,rfl⟩ := s
  obtain ⟨v,j,r,k⟩ := D.region_witness m
  have eq := D.boundary_unique a fr j (bounds_mix b c hp.le hq.le e) r (D.point_mix t u p q e)
  let L := D.plane w f
  let F := D.level w L
  rw [eq,price_mix,(D.level_aff _ _).2 _ _ _ _ e] at k
  have h : p * price w t + q * price w u = p * F (D.point t) + q * F (D.point u) := k
  have l : F (D.point t) ≤ price w t := D.level_le _ _ _ b
  have d : F (D.point u) ≤ price w u := D.level_le _ _ _ c
  refine ⟨D.witness_mem g t b rfl ?_,D.witness_mem g u c rfl ?_⟩
  · apply le_antisymm _ l
    change price w t ≤ F (D.point t)
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,mul_le_mul_of_nonneg_left d hq.le]
  · apply le_antisymm _ d
    change price w u ≤ F (D.point u)
    apply le_of_mul_le_mul_left _ hq
    linarith only [h,mul_le_mul_of_nonneg_left l hp.le]

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
