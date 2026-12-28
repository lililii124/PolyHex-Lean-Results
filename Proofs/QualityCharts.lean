import QualityScales
import UniformBands
import ChildTets

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical SJ Frame

variable {η : ℝ} {T : Set FourNodes} {W : Set ℝ}

def Passages (B : ChartFamily (Tet TetPassage.v)) (T : Set FourNodes) (W : Set ℝ) :=
  ∀ (z : Zoom) (e : Chart) (x : FourNodes) (w : Fin 4 → ℝ),
    Realizes e.toLinearMap referenceTetra x w → z.apply ∘ x ∈ T →
    (∀ j, w j ∈ W) → B.Contains z e.toLinearMap

theorem passage_family (t : Tets T) (s : Scalars W) :
    ∃ B : ChartFamily (Tet TetPassage.v), Passages B T W := by
  obtain ⟨B,h⟩ := ChartFamily.compact_frames referenceTetra id referenceTetra_independent t s
  exact ⟨B,fun z e x w m f b => h z _ x w m f b⟩

theorem Initial.charts (h : Initial η T W) :
    ∃ (A : ChartFamily Turns.roof) (B : ChartFamily (Tet TetPassage.v)) (V : Set FourNodes),
    Tets V ∧ ∀ {K : Set X} {F q : ℕ} {Q : Grid K F q}, Domain K →
      ∀ (f : Fan Q) (_o : Schedule Q) (z : Zoom), z.origin = f.z → Normalized η Q z →
      ∃ (p : Plan Q) (D : p.Charts), Plan.Conditioned A B V z D := by
  obtain ⟨V,v,plans⟩ := h.plans
  obtain ⟨W',s,link⟩ := linked_weights h.scalars
  obtain ⟨A,a⟩ := pyramid_family (h.tets.union v) s
  obtain ⟨B,b⟩ := passage_family v s
  refine ⟨A,B,V,v,?_⟩
  intro K F q Q d f o z oz n
  obtain ⟨p,eq,hit⟩ := plans d f o z oz n
  choose D t w using h.fitted link p d eq n
  refine ⟨p,D,?_,?_,fun i => (p.mapped i hit).2.2.2⟩
  · intro i side
    cases side
    · exact a z (D i).left _ _ (D i).l (Or.inl (t i)) (w i).1
    · exact a z (D i).right _ _ (D i).r (Or.inr (p.mapped i hit).1) (w i).2.1
  · intro i side
    cases side
    · exact b z (D i).first _ _ (D i).a (p.mapped i hit).2.1 (w i).2.2.1
    · exact b z (D i).last _ _ (D i).b (p.mapped i hit).2.2.1 (w i).2.2.2

end PolyHex.Prescribed.Unnumbered.Pairing
