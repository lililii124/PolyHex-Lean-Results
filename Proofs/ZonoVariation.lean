import ZonoSlope

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ} (D : Data n) {w : Params n} {f : Triple n}

def root (w : Params n) (L M : Form) (j : Fin n) :=
  -(D.gain w L j) / M (D.edge j)

theorem extra_sum (g : D.generic w) (k : Fin 3) (a : ℝ) :
    (∑ j, if D.gain w (D.plane w f) j = 0 then max (D.dir f k a (D.edge j)) 0 else 0)
      = max a 0 := by
  rw [Finset.sum_eq_single (f k)]
  · rw [if_pos ((D.gain_zero g f _).mpr (mem_range_self _)),D.dir_self]
  · intro j _ h
    split
    next e =>
      obtain ⟨i,rfl⟩ := (D.gain_zero g f _).mp e
      rw [D.dir_off a (fun r => h (congrArg f r)),max_self]
    rfl
  · simp

theorem first_variation (g : D.generic w) (x : X) (k : Fin 3) (a : ℝ)
    {t : ℝ} (h : 0 ≤ t) (l : ∀ j, 0 < D.root w (D.plane w f) (D.dir f k a) j →
      t ≤ D.root w (D.plane w f) (D.dir f k a) j) :
    D.level w (D.plane w f + t • D.dir f k a) x = D.level w (D.plane w f) x +
      t * (a * (D.axes f).symm (x - D.base w f) k - max a 0) := by
  let L := D.plane w f
  let M := D.dir f k a
  have rise : (∑ j, max (D.gain w (L + t • M) j) 0) =
      (∑ j, max (D.gain w L j) 0) + t * (M (D.base w f-D.origin) + max a 0) := by
    have term (j) : max (D.gain w (L+t • M) j) 0 =
        max (D.gain w L j) 0 + t * (D.start w L j * M (D.edge j) +
          if D.gain w L j = 0 then max (M (D.edge j)) 0 else 0) := by
      rw [gain_add]
      exact until_root h (l j)
    simp_rw [term]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
      show (∑ j, if D.gain w L j = 0 then max (M (D.edge j)) 0 else 0) = max a 0
        from D.extra_sum (f:=f) g k a]
    have r : M (D.base w f-D.origin) = ∑ j, D.start w L j * M (D.edge j) := by
      simp only [base,point,add_sub_cancel_left,map_sum,map_smul,smul_eq_mul,L]
    rw [r]
  change (L + t • M) (x-D.origin) - (∑ j, max (D.gain w (L + t • M) j) 0) =
    L (x-D.origin) - (∑ j, max (D.gain w L j) 0) + t * (M (x-D.base w f) - max a 0)
  rw [rise,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  simp only [map_sub]
  ring

theorem next_triple (w : Params n) (k : Fin 3) (a t : ℝ) (j : Fin n)
    (b : 0 < D.root w (D.plane w f) (D.dir f k a) j)
    (e : D.root w (D.plane w f) (D.dir f k a) j = t) :
    ∃ q : Triple n, D.plane w f + t • D.dir f k a = D.plane w q := by
  have out : j ∉ range f := by
    rintro ⟨i,rfl⟩
    simp [root,gain,exact_on] at b
  let u := fun i : Fin 3 => if i = k then j else f i
  have inj : Function.Injective u := by
    intro i r h
    by_cases s : i = k <;> by_cases v : r = k
    · exact s.trans v.symm
    · simp only [u,s,v,if_true,if_false] at h
      exact (out ⟨r,h.symm⟩).elim
    · simp only [u,s,v,if_true,if_false] at h
      exact (out ⟨i,h⟩).elim
    simp only [u,s,v,if_false] at h
    exact f.injective h
  refine ⟨⟨u,inj⟩,D.unique_plane _ _ _ ?_⟩
  intro i
  change (D.plane w f + t • D.dir f k a) (D.edge (u i)) = w (u i)
  rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  by_cases s : i = k
  · have nz : D.dir f k a (D.edge j) ≠ 0 := by
      intro r
      simp [root,r] at b
    have h := (div_eq_iff nz).mp e
    unfold gain at h
    rw [show u i = j from if_pos s]
    linarith only [h]
  rw [show u i = f i from if_neg s,D.dir_off a s,mul_zero,add_zero,D.exact_on]

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
