import TerminalShapes
import ChildTets
import WeightedHalfFit
namespace PolyHex.Prescribed.Unnumbered.SJ
open Cubical Set LocalSplit RealWeights
open Weights (Pair)

def Capped (W : Set ℝ) (w : TileRule.Weight) := ∀ E x, (w E x).val ∈ W

def SmallPair (W : Set ℝ) (a : Pair Positive) := a.a.val ∈ W ∧ a.b.val ∈ W

structure SmallPiece (W : Set ℝ) (p : PieceR) : Prop where
  e : SmallPair W p.e
  g : SmallPair W p.g
  overE : SmallPair W p.overE
  overG : SmallPair W p.overG

variable {W : Set ℝ} {T : Set FourNodes}

theorem SmallPiece.swap {p : PieceR} (h : SmallPiece W p) : SmallPiece W (other p) :=
  ⟨h.g,h.e,h.overG,h.overE⟩

theorem piece_shapes (ht : Tets T) (hw : Scalars W) :
    ∃ S, Shapes S ∧ ∀ (z : Zoom) (v : FourNodes) (hv : AffineIndependent ℝ v),
      z.apply ∘ v ∈ T → ∀ p : PieceR, SmallPiece W p → Within S z (placed hv p) := by
  obtain ⟨V,sv,q⟩ := hw.ratios hw
  obtain ⟨S,c,f⟩ := terminal_shapes ht hw sv
  refine ⟨S,c,fun z v hv m p a => f z v hv m _ (singletons_pos p) _ (chart_pos p) ?_ ?_⟩
  · intro i
    fin_cases i
    · exact q _ a.overE.1 _ a.g.1
    · exact q _ a.overG.1 _ a.e.1
    · exact q _ a.overG.2 _ a.e.2
  · intro i
    fin_cases i
    · exact a.e.1
    · exact a.e.2
    · exact a.g.1
    · exact a.g.2

theorem exchange_shapes (ht : Tets T) (hw : Scalars W) :
    ∃ S, Shapes S ∧ ∀ (z : Zoom) (v : FourNodes), AffineIndependent ℝ v →
      z.apply ∘ v ∈ T → ∀ p : PieceR, SmallPiece W p → exchange p →
        ∃ L : HexFilling (hull v) (Fin 86), Prescribes L v p ∧ Within S z L := by
  obtain ⟨U,hu,perm⟩ := ht.permute
  obtain ⟨S,c,f⟩ := piece_shapes hu hw
  refine ⟨S,c,fun z v hv m p a ex => ?_⟩
  rcases ex with h|h
  · exact ⟨placed hv p,placed_prescribes hv p h,f z v hv (perm (Equiv.refl _) _ m) p a⟩
  · rw [← rotated_hull v]
    have i : AffineIndependent ℝ (rotated v) := hv.comp_embedding rotate.toEmbedding
    exact ⟨placed i (other p),rotated_skin (placed_prescribes i _ h),
      f z _ i (perm rotate _ m) _ a.swap⟩

theorem Capped.two {w} (a : Capped W w) (v) : SmallPiece W (TileRule.data22 w v) :=
  ⟨⟨a _ _,a _ _⟩,⟨a _ _,a _ _⟩,⟨a _ _,a _ _⟩,⟨a _ _,a _ _⟩⟩

theorem allocated (hw : Scalars W) :
    ∃ V, Scalars V ∧ ∀ w, Capped W w → ∀ v i, SmallPiece V (allocation (TileRule.data31 w v) i) := by
  obtain ⟨U,hu,r⟩ := hw.ratios hw
  let V := W ∪ U ∪ {1}
  refine ⟨V,(hw.union hu).union Scalars.one,fun w h v i => ?_⟩
  let p := TileRule.data31 w v
  have wv (E x) : (w E x).val ∈ V := Or.inl (Or.inl (h _ _))
  have inn (k) : (interiorWeight p k).val ∈ V := by
    fin_cases k
    · exact Or.inl (Or.inr (r _ (h _ _) _ (h _ _)))
    · exact Or.inl (Or.inr (r _ (h _ _) _ (h _ _)))
    · exact Or.inr rfl
  have e (k) : SmallPair V (pick p.edges k) := by
    fin_cases k <;> exact ⟨wv _ _,wv _ _⟩
  have b (k) : (pick p.atB k).val ∈ V := by fin_cases k <;> exact wv _ _
  have d (k) : (pick p.atD k).val ∈ V := by fin_cases k <;> exact wv _ _
  exact ⟨e i,⟨b 0,d 0⟩,⟨b i,d i⟩,⟨inn (major i 0),inn (major i 1)⟩⟩

end PolyHex.Prescribed.Unnumbered.SJ
