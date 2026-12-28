import SwitchRebuild
import ReflexHex

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical
variable {K : Set X} {F q T : ℕ} {B R : Finset Tuple} {Q : Grid K F q}
    {diag : Fin F → Bool} {α : Tuple → Bool}

theorem compatible_switch (d : Domain K) (t : Compatible Q diag T) (δ : Fin F → Bool) :
    ∃ U, ∃ s : Compatible Q δ U, (Q.Rational → t.Rational → s.Rational) ∧
      U ≤ 8*T+2*F ∧ U ≤ 12*T := by
  obtain ⟨U,r,z,p,rat,b⟩ := peaks_bound pyramid_steps d t
  obtain ⟨s,q⟩ := Switch.rebuild p δ d
  exact ⟨U,s,fun h m => q h (rat h m),b⟩

theorem change_diagonals (d : Domain K) (s : Surface K B)
    (t : Triangulation K B α R) (δ : Tuple → Bool) :
    ∃ V, Triangulation K B δ V ∧ V.card ≤ 8*R.card+2*B.card ∧ V.card ≤ 12*R.card := by
  obtain ⟨_,Q,l⟩ := s.grid
  obtain ⟨a⟩ := l.compatible t
  obtain ⟨U,r,_,b,c⟩ := compatible_switch d a (fun i => δ (Q.quad i).v)
  obtain ⟨_,V,m,n,agree⟩ := l.triangulation r
  refine ⟨V,⟨m.full,m.distinct,m.cover,m.meet,fun S => ?_⟩,n.le.trans b,n.le.trans c⟩
  rw [m.skin,l.halves,l.halves]
  simp only [agree]

theorem prescribed_iff : ReflexTetTarget ↔
    ∃ a : ℕ, 0 < a ∧ ∀ K B, Domain K → Surface K B →
      ∀ δ, ∃ T, Triangulation K B δ T ∧ T.card ≤ a * (B.card + reflexCount K B ^ 2) := by
  constructor
  · rintro ⟨a,h,b⟩
    refine ⟨12*a,Nat.mul_pos (by decide) h,fun K B d s δ => ?_⟩
    obtain ⟨_,_,t,n⟩ := b K B d s
    obtain ⟨V,v,_,l⟩ := change_diagonals d s t δ
    exact ⟨V,v,l.trans ((Nat.mul_le_mul_left _ n).trans_eq (Nat.mul_assoc _ _ _).symm)⟩
  rintro ⟨a,h,b⟩
  exact ⟨a,h,fun K B d s => ⟨fun _ => false,b K B d s _⟩⟩

end PolyHex.Prescribed.Unnumbered
