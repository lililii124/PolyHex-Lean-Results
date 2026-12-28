import LinearCleanup
import ReflexHex

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical
variable {K : Set X} {B : Finset Tuple} {F q T : ℕ} {Q : Grid K F q}
  {diag : Fin F → Bool}

theorem cleanup_tets (d : Domain K) (l : Lists Q B) (t : Refined Q diag T) :
    ∃ δ R, Triangulation K B δ R ∧ R.card ≤ 16385 * T ∧
      ∀ i, δ (Q.quad i).v = diag i := by
  obtain ⟨U,c,_,b⟩ := Sweep.linear t d
  obtain ⟨δ,R,m,a,h⟩ := l.triangulation c
  exact ⟨δ,R,m,a.le.trans b,h⟩

theorem cleanup_mesh (d : Domain K) (l : Lists Q B) (p : Cycles K B) (t : Refined Q diag T) :
    ∃ C, Mesh K B C ∧ C.card ≤ (385568 * 16385) * T ∧
      (RationalSurface B → RationalMesh C) := by
  obtain ⟨_,_,m,b,_⟩ := cleanup_tets d l t
  obtain ⟨C,v,n,r⟩ := size_from_tets d l.surface p m
  exact ⟨C,v,n.trans ((Nat.mul_le_mul_left _ b).trans_eq (Nat.mul_assoc _ _ _).symm),r⟩

theorem reflex_refinement_iff : ReflexTetTarget ↔ RefinedBudget := by
  constructor
  · rintro ⟨a,pos,c⟩
    refine ⟨a,pos,fun K B d s => ?_⟩
    obtain ⟨q,Q,l⟩ := s.grid
    obtain ⟨δ,R,m,b⟩ := c K B d s
    obtain ⟨t⟩ := l.compatible m
    exact ⟨q,Q,l,fun i => δ (Q.quad i).v,R.card,⟨t.toRefined⟩,b⟩
  rintro ⟨a,pos,c⟩
  refine ⟨16385*a,Nat.mul_pos (by decide) pos,fun K B d s => ?_⟩
  obtain ⟨_,Q,l,_,_,⟨t⟩,b⟩ := c K B d s
  obtain ⟨δ,R,m,n,_⟩ := cleanup_tets d l t
  exact ⟨δ,R,m,n.trans ((Nat.mul_le_mul_left _ b).trans_eq (Nat.mul_assoc _ _ _).symm)⟩

theorem reflex_hex_of_refinement (h : RefinedBudget) : ReflexHexTarget :=
  reflex_hex_of_tets (reflex_refinement_iff.mpr h)

end PolyHex.Prescribed.Unnumbered
