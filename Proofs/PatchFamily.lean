import CommonExchange

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical TileRule
noncomputable section
variable {I : Type} (b : I → Patch)

abbrev Index := Σ i, Fin (b i).ts.length

def row (a : Index b) : Fin 4 → X := (b a.1).C.v a.2
def region := ⋃ i, (b i).R

def Conforming : Prop :=
  ∀ i j, i ≠ j → ∀ r s, IsExtreme ℝ (Tet ((b i).C.v r))
    (Tet ((b i).C.v r) ∩ Tet ((b j).C.v s))

variable {b}

theorem row_inside (a : Index b) : Tet (row b a) ⊆ (b a.1).P :=
  ((b a.1).C.subset a.2).trans (b a.1).sub

theorem Separate.distinct (sep : Separate b) : Function.Injective (fun a => Tet (row b a)) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ eq
  by_cases h : i = j
  · subst j
    exact congrArg (Sigma.mk i) ((b i).C.unique eq)
  let a : Index b := ⟨i,r⟩
  let d : Index b := ⟨j,s⟩
  have inside : ∃ y, y ∈ interior (Tet (row b a)) :=
    ⟨_, CenterSplit.center_mem ((b i).C.rank r)⟩
  obtain ⟨y,hy⟩ := inside
  have m : Tet (row b a) = Tet (row b d) := eq
  exact False.elim (disjoint_left.mp (sep i j h)
    (interior_mono (row_inside a) hy) (row_inside d (m.subset (interior_subset hy))))

variable [Fintype I]

def combined (sep : Separate b) (ok : Conforming b)
    (e : Fin (Fintype.card (Index b)) ≃ Index b) :
    TetCover (Fintype.card (Index b)) (region b) where
  v j := row b (e j)
  rank j := (b (e j).1).C.rank (e j).2
  meet := by
    intro a d
    suffices ∀ u v, IsExtreme ℝ (Tet (row b u)) (Tet (row b u) ∩ Tet (row b v)) from
      this (e a) (e d)
    rintro ⟨i,t⟩ ⟨j,s⟩
    by_cases h : i = j
    · subst j
      exact (b i).C.meet t s
    exact ok i j h t s
  unique := sep.distinct.comp e.injective
  cover := by
    ext x
    simp only [region,mem_iUnion]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨_,(b (e i).1).C.subset (e i).2 h⟩
    · rintro ⟨i,h⟩
      obtain ⟨j,m⟩ := ((b i).C.covered x).mp h
      exact ⟨e.symm ⟨i,j⟩,by rw [e.apply_symm_apply];exact m⟩

def size (b : I → Patch) (u : Index b) : ℕ :=
  cost (b u.1).c ((b u.1).ts.get u.2)

def total (b : I → Patch) : ℕ := ∑ i, budget (b i).c (b i).ts

theorem size_sum (e : Fin (Fintype.card (Index b)) ≃ Index b) :
    (∑ i, size b (e i)) = total b := by
  rw [Equiv.sum_comp e (size b),← Finset.univ_sigma_univ,Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact Fin.sum_univ_get' (b i).ts (cost (b i).c)

variable {Z : TileRule.Relation} {g : Weight}

theorem Patch.sized (B : Patch) (a : B.accepts g) (l : ColorChart B.n B.points B.c Z)
    (i : Fin B.ts.length) :
    ∃ L : HexFilling (Tet (B.C.v i)) (Fin (cost B.c (B.ts.get i))),
      Ready g Z L (B.C.v i) := by
  have m := List.get_mem B.ts i.val i.isLt
  have f := B.check (B.ts.get i) m
  have h := B.C.rank i
  rw [B.place.atRow] at h ⊢
  exact ready g Z f h (fun j k => l _ (f.2.1 j) _ (f.2.1 k)) (a _ m)

theorem fill_total (sep : Separate b) (ok : Conforming b)
    (colors : ∀ i, ColorChart (b i).n (b i).points (b i).c Z) (w : Weight) :
    ∃ L : HexFilling (region b) (Fin (total b)),
      ∀ t : Fin 3 → X, AffineIndependent ℝ t → Tri t ⊆ frontier (region b) →
        (∃ i j, range t ⊆ range ((b i).C.v j)) →
        ¬ Z (t 0) (t 1) → Z (t 1) (t 2) → Mixed w L (t 0) (t 1) (t 2) := by
  classical
  let e := (Fintype.equivFin (Index b)).symm
  let C := combined sep ok e
  obtain ⟨g,a,fix,free⟩ := common_exchange sep w
  have h (j) : ∃ L : HexFilling (Tet (C.v j)) (Fin (size b (e j))),
      Ready g Z L (C.v j) :=
    (b (e j).1).sized (a _) (colors _) (e j).2
  choose L fit using h
  let G := C.refined L fit
  let J := Σ i, Fin (size b (e i))
  have num : Fintype.card J = total b := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact size_sum e
  let f := (Fintype.equivFinOfCardEq num).symm
  refine ⟨G.reindex f,?_⟩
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

end
end PolyHex.Prescribed.Unnumbered.LocalScheme
