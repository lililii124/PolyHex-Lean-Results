import CutCode

namespace PolyHex.Prescribed.Unnumbered.OrderedCut
open Set Cubical CutGrid PlaneCut HullVertices
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable (P : Planes Q diag)

include P in
theorem bounded (D : Domain K) :
    ∃ T, ∃ t : Refined Q diag T, (Q.Rational → t.Rational) ∧ T ≤ 4096 * F^3 := by
  letI := P.finite_keys D
  letI := Fintype.ofFinite P.Keys
  let e := Fintype.equivFin P.Keys
  refine ⟨_,⟨P.points ∘ e.symm,fun _ => P.independent D _,
    (P.injective D).comp e.symm.injective,?_,fun i j => P.contact D _ _,
    fun i j => P.prescribed_trace D _ j⟩,fun r _ k => P.rational_points D r _ k,count P D⟩
  intro x
  rw [P.cover_all D x]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨e p,by simp only [Function.comp_apply,Equiv.symm_apply_apply]; exact hp⟩
  · rintro ⟨i,h⟩
    exact ⟨e.symm i,h⟩

theorem initial_bound (D : Domain K) (Q : Grid K F q) (diag : Fin F → Bool) :
    ∃ T, ∃ t : Refined Q diag T, (Q.Rational → t.Rational) ∧ T ≤ 4096 * F^3 := by
  obtain ⟨P⟩ := CutGrid.make Q diag
  exact bounded P D

end PolyHex.Prescribed.Unnumbered.OrderedCut
