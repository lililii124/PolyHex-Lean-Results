import BoundedExchange
import OrderedShapes
namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical TileRule SJ
variable {T : Set FourNodes} {W V : Set ℝ} {S : Set Nodes}
variable {I : Type} [Fintype I] {b : I → Patch} {Z : TileRule.Relation}

theorem fill_quality (sep : Separate b) (ok : Conforming b)
    (sub : W ⊆ V) (sol : ∀ i, RangeSolver W V (b i).c (b i).ts)
    (hQ : AllOrders T V S) (z : Zoom) (shape : ∀ i j, z.apply ∘ (b i).C.v j ∈ T)
    (colors : ∀ i, ColorChart (b i).n (b i).points (b i).c Z) (w : Weight) (hw : Capped W w) :
    ∃ L : HexFilling (region b) (Fin (total b)), Within S z L ∧
      ∀ t : Fin 3 → X, AffineIndependent ℝ t → Tri t ⊆ frontier (region b) →
        (∃ i j, range t ⊆ range ((b i).C.v j)) →
        ¬ Z (t 0) (t 1) → Z (t 1) (t 2) → Mixed w L (t 0) (t 1) (t 2) := by
  classical
  let e := (Fintype.equivFin (Index b)).symm
  let C := combined sep ok e
  obtain ⟨g,cap,a,fix,free⟩ := common_range sep sub sol w hw
  have h (j) : ∃ L : HexFilling (Tet (C.v j)) (Fin (size b (e j))),
      Ready g Z L (C.v j) ∧ Within S z L :=
    hQ.sized z (b (e j).1) cap (shape _) (a _) (colors _) (e j).2
  choose L fit bound using h
  let G := C.refined L fit
  let J := Σ i, Fin (size b (e i))
  have num : Fintype.card J = total b := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact size_sum e
  let f := (Fintype.equivFinOfCardEq num).symm
  have lim : Within S z G := fun u => bound u.1 u.2
  refine ⟨G.reindex f,lim.renumber f,?_⟩
  rintro t ht skin ⟨i,j,s⟩ diff same
  have occ : ∃ i, range t ⊆ range (C.v i) := by
    refine ⟨e.symm ⟨i,j⟩,?_⟩
    change range t ⊆ range (row b (e _))
    rw [e.apply_symm_apply]
    exact s
  have m := C.refined_mixed L fit t ht occ diff same
  have clear (k) : Disjoint (convexHull ℝ ({t 0,t 1,t 2} : Set X)) (interior (b k).R) := by
    rw [← LocalSplit.branch_tri]
    have et : ![t 0,t 1,t 2] = t := by funext l; fin_cases l <;> rfl
    rw [et]
    exact disjoint_left.mpr fun _ hx hy =>
      (skin hx).2 (interior_mono (subset_iUnion (fun j => (b j).R) k) hy)
  unfold Mixed at m
  rw [free _ _ clear,fix {t 1,t 2} (t 1) (by simp),fix {t 1,t 2} (t 2) (by simp)] at m
  exact LocalSplit.carried_mono m (fun S hs => (G.reindex_facet f S).mpr hs)

end PolyHex.Prescribed.Unnumbered.LocalScheme
