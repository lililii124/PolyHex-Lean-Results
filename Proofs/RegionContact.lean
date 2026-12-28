import ProjectionRegion

namespace PolyHex.Prescribed.Unnumbered.Lift.View.Sight
open Set Cubical
variable {P : Set X} {B : Finset Tuple} {Q : Set Y}
variable {D : Diagram P B Q} (s : Sight D) (i : Side P Q)

theorem tie {f g : X → ℝ} (p : Aff f) (q : Aff g) {A : Set X} (c : Convex ℝ A)
    (h : ∀ x ∈ A, f x ≤ g x) :
    Convex ℝ (equalizer A f g) ∧ IsExtreme ℝ A (equalizer A f g) := by
  refine ⟨?_,fun _ a => a.1,?_⟩
  · intro x hx y hy a b r t e
    refine ⟨c hx.1 hy.1 r t e,?_⟩
    rw [p.2 _ _ _ _ e,q.2 _ _ _ _ e,hx.2,hy.2]
  · rintro x hx y hy _ m ⟨a,b,r,t,e,rfl⟩
    have z := m.2
    rw [p.2 _ _ _ _ e,q.2 _ _ _ _ e] at z
    have l := mul_le_mul_of_nonneg_left (h x hx) r.le
    have k := mul_le_mul_of_nonneg_left (h y hy) t.le
    exact ⟨⟨hx,mul_left_cancel₀ r.ne' (by linarith only [l,k,z])⟩,
      ⟨hy,mul_left_cancel₀ t.ne' (by linarith only [l,k,z])⟩⟩

noncomputable def score (x : X) := s.value i (base x)

theorem score_aff : Aff (s.score i) := ⟨s.cont i,s.mix i⟩

theorem meet (j) : IsExtreme ℝ (s.region i) (s.region i ∩ s.region j) := by
  have eq : s.region i ∩ s.region j = equalizer (s.region i) (s.score j) (s.score i) := by
    ext x
    constructor
    · exact fun h => ⟨h.1,le_antisymm (h.1.2 j) (h.2.2 i)⟩
    · exact fun h => ⟨h.1,h.1.1,fun k => (h.1.2 k).trans_eq h.2.symm⟩
  rw [eq]
  exact (tie (s.score_aff j) (s.score_aff i) (s.convex i) (fun _ h => h.2 j)).2

def rim := equalizer P (s.score i) (fun _ => 1)

theorem rim_face : Convex ℝ (s.rim i) ∧ IsExtreme ℝ P (s.rim i) :=
  tie (s.score_aff i) ⟨continuous_const,fun x y a b h => by simp [h]⟩
    D.input.2.2.1 (fun x hx => (s.input x).mp hx i)

theorem rim_eq : s.rim i = s.region i ∩ frontier P := by
  ext x
  constructor
  · intro m
    have e : s.value i (base x) = 1 := m.2
    refine ⟨⟨m.1,fun j => ((s.input x).mp m.1 j).trans_eq e.symm⟩,
      subset_closure m.1,fun g => ?_⟩
    exact (D.strict g i).ne' (((D.cut i).weight_one s.v (s.clear i).ne' _).mp e)
  · exact fun m => ⟨m.1.1,s.at_edge m.1 m.2⟩

theorem within : s.region i ⊆ P := fun _ h => h.1

end PolyHex.Prescribed.Unnumbered.Lift.View.Sight
