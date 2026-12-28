import ZonoMerge

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
open Set Cubical BoundaryQuads
noncomputable section
variable {n : ℕ}

theorem drop (Z : SumData (n+1)) (i) (e : Z.edge i = 0) :
    ∃ W : SumData n, W.solid = Z.solid := by
  let W : SumData n := ⟨Z.origin,Z.edge ∘ i.succAbove⟩
  have k (t : Params (n+1)) : Z.point t = W.point (t ∘ i.succAbove) := by
    rw [point,Fin.sum_univ_succAbove _ i,e,smul_zero,zero_add]
    rfl
  refine ⟨W,?_⟩
  ext x
  constructor
  · rintro ⟨u,m,rfl⟩
    let t : Params (n+1) := Fin.insertNth (α := fun _ => ℝ) i 0 u
    have l : t ∘ i.succAbove = u := funext fun j => Fin.insertNth_apply_succAbove i _ _ j
    refine ⟨t,?_,by rw [k,l]⟩
    rw [bounds,Fin.forall_iff_succAbove i]
    exact ⟨by simp [t],fun j => by simpa only [t,Fin.insertNth_apply_succAbove] using m j⟩
  rintro ⟨t,m,rfl⟩
  exact ⟨t ∘ i.succAbove,fun j => m _,(k t).symm⟩

theorem fewer (Z : SumData (n+1)) (h : ¬ Z.reduced) :
    ∃ W : SumData n, W.solid = Z.solid := by
  unfold reduced at h
  rw [not_and_or] at h
  rcases h with m|m
  · push_neg at m
    obtain ⟨i,k⟩ := m
    exact Z.drop i k
  push_neg at m
  obtain ⟨i,j,e,a,k⟩ := m
  obtain ⟨W,l⟩ := (Z.merge i j a).drop i (by simp [merge])
  exact ⟨W,l.trans (Z.merge_solid e k)⟩

theorem normalize (Z : SumData n) :
    ∃ k ≤ n, ∃ W : SumData k, W.reduced ∧ W.solid = Z.solid := by
  induction n with
  | zero => exact ⟨0,le_rfl,Z,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,rfl⟩
  | succ n ih =>
    by_cases r : Z.reduced
    · exact ⟨_,le_rfl,Z,r,rfl⟩
    obtain ⟨W,e⟩ := Z.fewer r
    obtain ⟨k,l,V,m,t⟩ := ih W
    exact ⟨k,Nat.le_succ_of_le l,V,m,t.trans e⟩

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.SumData
