import CutInitial
import RefinedBounds

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical
variable {K : Set X} {B : Finset Tuple} {F q : ℕ}

theorem cubic_compatible (d : Domain K) (Q : Grid K F q) (diag : Fin F → Bool) :
    ∃ U, ∃ r : Compatible Q diag U, (Q.Rational → r.Rational) ∧
      U ≤ (16385 * 4096) * F^3 := by
  obtain ⟨T,t,rat,n⟩ := OrderedCut.initial_bound d Q diag
  obtain ⟨U,r,h,b⟩ := Sweep.linear t d
  exact ⟨U,r,h ∘ rat,b.trans ((Nat.mul_le_mul_left _ n).trans_eq (Nat.mul_assoc _ _ _).symm)⟩

theorem cubic_tets (d : Domain K) (s : Surface K B) (δ : Tuple → Bool) :
    ∃ R, Triangulation K B δ R ∧ R.card ≤ (16385 * 4096) * B.card^3 := by
  obtain ⟨_,Q,l⟩ := s.grid
  obtain ⟨U,r,_,b⟩ := cubic_compatible d Q (fun i => δ (Q.quad i).v)
  obtain ⟨_,R,tri,n,agree⟩ := l.triangulation r
  refine ⟨R,⟨tri.full,tri.distinct,tri.cover,tri.meet,fun S => ?_⟩,n.le.trans b⟩
  rw [tri.skin,l.halves,l.halves]
  simp only [agree]

theorem cubic_hex (d : Domain K) (s : Surface K B) (p : Cycles K B) :
    ∃ C, Mesh K B C ∧ C.card ≤ (385568 * (16385 * 4096)) * B.card^3 ∧
      (RationalSurface B → RationalMesh C) := by
  obtain ⟨_,t,b⟩ := cubic_tets d s (fun _ => false)
  obtain ⟨C,m,n,r⟩ := size_from_tets d s p t
  exact ⟨C,m,n.trans ((Nat.mul_le_mul_left _ b).trans_eq (Nat.mul_assoc _ _ _).symm),r⟩

end PolyHex.Prescribed.Unnumbered
