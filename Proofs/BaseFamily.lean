import PositiveVolume

namespace PolyHex.Prescribed.Unnumbered.SJ.Volume
open Set Cubical
noncomputable section

def Separated (η : ℝ) (q : FourNodes) :=
  ∀ j : Fin 4, η ≤ |det (q j) (q (j+1)) (q (j+2))|

abbrev Record := FourNodes × (Fin 4 → ℝ)

def constraints (η : ℝ) : Set Record := {p |
  Separated η p.1 ∧ p.2 0 + p.2 2 = 1 ∧ p.2 1 + p.2 3 = 1 ∧
  p.2 0 • p.1 0 + p.2 2 • p.1 2 = p.2 1 • p.1 1 + p.2 3 • p.1 3}

def admissible (η : ℝ) : Set Record :=
  (Metric.closedBall 0 1 ×ˢ Icc 0 1) ∩ constraints η

variable {η : ℝ}

theorem compact (η : ℝ) : IsCompact (admissible η) := by
  have v (i) : Continuous (fun p : Record => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have w (i) : Continuous (fun p : Record => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have sep : IsClosed {p : Record | Separated η p.1} := by
    unfold Separated
    simp only [setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (Sign.cont_det (v i) (v (i+1)) (v (i+2))).abs
  have cl : IsClosed (constraints η) :=
    sep.inter ((isClosed_eq ((w 0).add (w 2)) continuous_const).inter
      ((isClosed_eq ((w 1).add (w 3)) continuous_const).inter
        (isClosed_eq (((w 0).smul (v 0)).add ((w 2).smul (v 2)))
          (((w 1).smul (v 1)).add ((w 3).smul (v 3))))))
  exact ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right cl

private theorem corner {a b c d : X} {x y z t : ℝ} (nn : 0 ≤ x)
    (s : x + z = 1) (e : x • a + z • c = y • b + t • d)
    (h : det b c d ≠ 0) : 0 < x := by
  refine lt_of_le_of_ne nn ?_
  rintro rfl
  rw [zero_add] at s
  rw [zero_smul,zero_add,s,one_smul] at e
  apply h
  rw [e]
  simp only [det,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem positive (h : 0 < η) {q : FourNodes} {w : Fin 4 → ℝ}
    (a : (q,w) ∈ admissible η) (i) : 0 < w i := by
  obtain ⟨⟨_,l,_⟩,b,s,t,e⟩ := a
  have nd (j : Fin 4) : det (q j) (q (j+1)) (q (j+2)) ≠ 0 :=
    abs_pos.mp (h.trans_le (b j))
  change w 0 + w 2 = 1 at s
  change w 1 + w 3 = 1 at t
  change w 0 • q 0 + w 2 • q 2 = w 1 • q 1 + w 3 • q 3 at e
  fin_cases i
  · exact corner (l 0) s e (nd 1)
  · exact corner (l 1) t (e.symm.trans (add_comm _ _)) (nd 2)
  · exact corner (l 2) ((add_comm _ _).trans s)
      (((add_comm _ _).trans e).trans (add_comm _ _)) (nd 3)
  · exact corner (l 3) ((add_comm _ _).trans t) ((add_comm _ _).trans e.symm) (nd 0)

def firstTet (q : FourNodes) : FourNodes := ![q 0,q 1,q 2,0]

theorem bounds (h : 0 < η) :
    ∃ T W, Tets T ∧ Scalars W ∧ (1:ℝ) ∈ W ∧
      ∀ q w, (q,w) ∈ admissible η → firstTet q ∈ T ∧ ∀ i, w i ∈ W := by
  have c := compact η
  have coord (i : Fin 4) : Continuous (fun p : Record => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have ft : Continuous (fun p : Record => firstTet p.1) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact coord 0
    · exact coord 1
    · exact coord 2
    · exact continuous_const
  have ht : Tets ((fun p => firstTet p.1) '' admissible η) := by
    refine ⟨c.image ft,?_⟩
    rintro _ ⟨⟨q,w⟩,a,rfl⟩
    apply independent
    change det (q 0 - 0) (q 1 - 0) (q 2 - 0) ≠ 0
    rw [sub_zero,sub_zero,sub_zero]
    exact abs_pos.mp (h.trans_le (a.2.1 0))
  have hw : Scalars (⋃ i, (fun p : Record => p.2 i) '' admissible η) := by
    refine ⟨isCompact_iUnion (fun i => c.image ((continuous_apply i).comp continuous_snd)),?_⟩
    intro r hr
    obtain ⟨i,⟨q,w⟩,a,rfl⟩ := mem_iUnion.mp hr
    exact positive h a i
  refine ⟨_,_,ht,hw.union Scalars.one,Or.inr rfl,?_⟩
  exact fun q w a => ⟨⟨(q,w),a,rfl⟩, fun i => Or.inl (mem_iUnion.mpr ⟨i,(q,w),a,rfl⟩)⟩

end
end PolyHex.Prescribed.Unnumbered.SJ.Volume
