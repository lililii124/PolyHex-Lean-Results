import OrderedPyramids

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}
variable (p : Plan Q) (i : Fin (F/2))

private theorem rename {a b : Fin 4 → X} {S : Set X} (h : AffineIndependent ℝ a ∧ Tet a = S)
    (e : Fin 4 → Fin 4) (inj : ∀ j k, e j = e k → j = k) (eq : b = a ∘ e) :
    AffineIndependent ℝ b ∧ Tet b = S := by
  have bi : Function.Bijective e :=
    Finite.injective_iff_bijective.mp (fun {j k} => inj j k)
  rw [eq,← h.2]
  refine ⟨h.1.comp_embedding (⟨e,bi.injective⟩ : Fin 4 ↪ Fin 4),?_⟩
  rw [Tet,range_comp,bi.surjective.range_eq,image_univ]
  rfl

theorem pair_slots (j) :
    (p.smallTet i j 2 = p.v i true j ∧ p.smallTet i j 3 = p.v i true (j+1)) ∨
    (p.smallTet i j 3 = p.v i true j ∧ p.smallTet i j 2 = p.v i true (j+1)) := by
  have slot2 : p.smallTet i j 2 = (Q.quad (p.index i true)).v (p.ix i true j) := rfl
  have slot3 : p.smallTet i j 3 = (Q.quad (p.index i true)).v (p.ix i true j + 1) := rfl
  rw [slot2,slot3]
  unfold ix v corner
  rcases slot_cases (p.order.reading (i,true)) j with h|h
  · exact Or.inl ⟨congrArg _ h.1,congrArg _ h.2⟩
  · exact Or.inr ⟨congrArg _ h.2,congrArg _ h.1⟩

theorem passage_a :
    AffineIndependent ℝ (passA (p.leftBase i) (p.rightBase i)) ∧
    Tet (passA (p.leftBase i) (p.rightBase i)) = p.piece i (some (some 0)) := by
  change AffineIndependent ℝ ![p.v i false 0,p.f.z,p.v i false 1,p.mid i] ∧
    Tet ![p.v i false 0,p.f.z,p.v i false 1,p.mid i] = _
  have m (j : Fin 4) (h : j < 2) : p.v i false j = p.v i true j :=
    p.order.fixed i j h
  rw [m 0 (by decide),m 1 (by decide)]
  rcases p.pair_slots i 0 with ⟨x,y⟩|⟨x,y⟩
  · refine rename (p.nondegenerate i 0) ![2,1,3,0] (by decide) ?_
    funext j; fin_cases j
    · exact x.symm
    · rfl
    · exact y.symm
    · rfl
  · refine rename (p.nondegenerate i 0) ![3,1,2,0] (by decide) ?_
    funext j; fin_cases j
    · exact x.symm
    · rfl
    · exact y.symm
    · rfl

theorem passage_b :
    AffineIndependent ℝ (passB (p.leftBase i) (p.rightBase i)) ∧
    Tet (passB (p.leftBase i) (p.rightBase i)) = p.piece i (some (some 3)) := by
  have m : p.rightBase i 0 = p.v i true 0 := (p.marked i).symm.trans
    (p.order.fixed i 0 (by decide))
  have w : p.rightBase i 1 = p.v i true 3 :=
    congrArg (Q.quad (p.index i true)).v (reverse_one _)
  unfold passB
  rw [m,w]
  rcases p.pair_slots i 3 with ⟨x,y⟩|⟨x,y⟩
  · refine rename (p.nondegenerate i 3) ![3,0,1,2] (by decide) ?_
    funext j; fin_cases j
    · exact y.symm
    · rfl
    · rfl
    · exact x.symm
  · refine rename (p.nondegenerate i 3) ![2,0,1,3] (by decide) ?_
    funext j; fin_cases j
    · exact y.symm
    · rfl
    · rfl
    · exact x.symm

theorem fitted (d : Domain K) : Nonempty (Frames (p.leftBase i) (p.rightBase i)) :=
  frames (p.marked i) (p.pyramid_targets i d).1 (ordered_cross _ _ _)
    (p.pyramid_targets i d).2.1 (ordered_cross _ _ _) (p.passage_a i).1 (p.passage_b i).1

theorem realizes (d : Domain K) (D : Frames (p.leftBase i) (p.rightBase i)) :
    Projection.F D.left.toLinearMap '' Turns.roof = p.piece i none ∧
    Projection.F D.first.toLinearMap '' Tet TetPassage.v = p.piece i (some (some 0)) ∧
    Projection.F D.last.toLinearMap '' Tet TetPassage.v = p.piece i (some (some 3)) ∧
    Projection.F D.right.toLinearMap '' Turns.roof = p.piece i (some none) :=
  ⟨D.l.hull.trans (p.pyramid_targets i d).2.2.1,D.a.hull.trans (p.passage_a i).2,
    D.b.hull.trans (p.passage_b i).2,D.r.hull.trans (p.pyramid_targets i d).2.2.2⟩

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
