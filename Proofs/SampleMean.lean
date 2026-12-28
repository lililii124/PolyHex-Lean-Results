import SampleCover

namespace PolyHex.Prescribed.Unnumbered.Sampling
open Set Cubical BoundaryQuads PlaneCut
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (P : CutGrid.Planes Q diag)
noncomputable section

def mean (a b c : X) := (3:ℝ)⁻¹ • (a+b+c)

def Together (x y z r : ℝ) :=
  (r ≤ x ∧ r ≤ y ∧ r ≤ z) ∨ (x ≤ r ∧ y ≤ r ∧ z ≤ r)

def CompatibleSigns (a b c : X) :=
  ∀ i, Together (P.form i a) (P.form i b) (P.form i c) (P.offset i)

def Gate (a b c : X) :=
  (∃ i, a ∈ (Q.quad i).body ∧ b ∈ (Q.quad i).body ∧ c ∈ (Q.quad i).body) ∨
  CompatibleSigns P a b c ∧ mean a b c ∈ K

private theorem avg {x y z r : ℝ} (h : Together x y z r) (e : r ≤ (3:ℝ)⁻¹ * (x+y+z)) :
    r ≤ x ∧ r ≤ y ∧ r ≤ z := by
  rcases h with m|⟨u,v,w⟩
  · exact m
  · exact ⟨by linarith,by linarith,by linarith⟩

private theorem sign {a b c : X} (s : CutGrid.Index F → Bool) (i : CutGrid.Index F) :
    Together (P.form i a) (P.form i b) (P.form i c) (P.offset i) ↔
      Together (normal P.form s i a) (normal P.form s i b) (normal P.form s i c)
        (level P.offset s i) := by
  cases e : s i <;> simp [normal,level,e,Together,or_comm]

theorem accepted {a b c : X} (s : Chamber P) (x : a ∈ P.Region s.val)
    (y : b ∈ P.Region s.val) (z : c ∈ P.Region s.val) (d : Domain K) : Gate P a b c := by
  refine Or.inr ⟨fun i => (sign P s.val i).mpr (Or.inl ⟨x i,y i,z i⟩),?_⟩
  apply (P.decomposition d).cover.subset
  refine mem_iUnion.mpr ⟨s,?_⟩
  intro i
  simp only [mean,map_smul,map_add,smul_eq_mul]
  linarith [x i,y i,z i]

theorem gate_sound (d : Domain K) (V : Set X) : Sound K V (Gate P) := by
  rintro a _ b _ c _ (⟨i,ha,hb,hc⟩|⟨sg,h⟩)
  · exact ⟨_,fun x hx => d.compact.isClosed.frontier_subset ((Q.skin x).mpr ⟨i,hx⟩),
      (Q.quad i).convex,ha,hb,hc⟩
  · obtain ⟨s,m⟩ := mem_iUnion.mp ((P.decomposition d).cover.symm.subset h)
    have valid (i) := avg ((sign P s.val i).mp (sg i))
      (by simpa only [mean,map_smul,map_add,smul_eq_mul] using m i)
    exact ⟨P.Region s.val,fun _ hx => (P.decomposition d).cover.subset
      (mem_iUnion.mpr ⟨s,hx⟩),cell_convex _ _ _,fun i => (valid i).1,
      fun i => (valid i).2.1,fun i => (valid i).2.2⟩

theorem finite_test (d : Domain K) {B} (l : Lists Q B) {V : Set X} (fin : V.Finite)
    (has : ∀ s : Chamber P, (P.Region s.val).extremePoints ℝ ⊆ V)
    (ends : ∀ j, (Q.edges j).1 ∈ V ∧ (Q.edges j).2 ∈ V) :
    (∃ C, Mesh K B C) ↔ F % 2 = 0 ∧ ∃ φ, Bits Q V (Gate P) φ := by
  have check : ∀ i, ∀ a ∈ V ∩ patch P i, ∀ b ∈ V ∩ patch P i,
      ∀ c ∈ V ∩ patch P i, Gate P a b c := by
    rintro (s|i) a ha b hb c hc
    · exact accepted P s ha.2 hb.2 hc.2 d
    · exact Or.inl ⟨i,ha.2,hb.2,hc.2⟩
  obtain ⟨C⟩ := sampled P d fin has ends check
  exact criterion C d l (gate_sound P d V)

end
end PolyHex.Prescribed.Unnumbered.Sampling
