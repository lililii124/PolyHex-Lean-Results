import ZonoVariation

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ} (D : Data n) {w : Params n} {x : X} {f : Triple n}

def Best (w : Params n) (x : X) (f : Triple n) : Prop :=
  ∀ g, D.level w (D.plane w g) x ≤ D.level w (D.plane w f) x

theorem best_exists (w : Params n) (x : X) : ∃ f, D.Best w x f := by
  classical
  obtain ⟨f,_,s⟩ := Finset.exists_max_image (Finset.univ : Finset (Triple n))
    (fun q => D.level w (D.plane w q) x) ⟨D.first,Finset.mem_univ _⟩
  exact ⟨f,fun g => s g (Finset.mem_univ _)⟩

theorem nonascent (g : D.generic w) (m : x ∈ D.solid) (best : D.Best w x f)
    (k : Fin 3) (a : ℝ) :
    a * (D.axes f).symm (x-D.base w f) k ≤ max a 0 := by
  classical
  by_contra! pos
  let L := D.plane w f
  let M := D.dir f k a
  let rate := a * (D.axes f).symm (x-D.base w f) k - max a 0
  have h : 0 < rate := sub_pos.mpr pos
  let R := D.root w L M
  let I := Finset.univ.filter (fun i => 0 < R i)
  have mem (i) : i ∈ I ↔ 0 < R i := by simp [I]
  by_cases found : I.Nonempty
  · obtain ⟨j,b,e⟩ := Finset.exists_min_image I R found
    have p := (mem _).mp b
    obtain ⟨q,t⟩ := D.next_triple w k a (R j) j p rfl
    have inc : D.level w L x < D.level w (L+R j • M) x := by
      rw [D.first_variation g x k a p.le (fun i u => e i ((mem i).mpr u))]
      exact lt_add_of_pos_right _ (mul_pos p h)
    change L + R j • M = D.plane w q at t
    rw [t] at inc
    exact not_le_of_gt inc (best q)
  obtain ⟨u,b,eq⟩ := m
  have bound (P) : D.level w P x ≤ price w u := by
    rw [← eq]
    exact D.level_le P _ _ b
  let t := (price w u-D.level w L x+1)/rate
  have p : 0 < t := div_pos (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (bound L)) one_pos) h
  have e : D.level w (L+t • M) x = D.level w L x + t*rate :=
    D.first_variation g x k a p.le (fun i v => (found ⟨i,(mem i).mpr v⟩).elim)
  have r : t * rate = price w u - D.level w L x + 1 := div_mul_cancel₀ _ h.ne'
  linarith only [bound (L+t • M),e,r]

theorem best_mem (g : D.generic w) (m : x ∈ D.solid) (best : D.Best w x f) :
    x ∈ D.region w f := by
  let u := (D.axes f).symm (x - D.base w f)
  have good (k : Fin 3) : 0 ≤ u k ∧ u k ≤ 1 := by
    have e : -1 * u k ≤ max (-1:ℝ) 0 := D.nonascent g m best k (-1)
    have h : 1 * u k ≤ max (1:ℝ) 0 := D.nonascent g m best k 1
    norm_num at e h
    exact ⟨by linarith,h⟩
  refine ⟨u,⟨fun k => (good k).1,fun k => (good k).2⟩,?_⟩
  dsimp only [u]
  rw [LinearEquiv.apply_symm_apply,add_sub_cancel]

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
