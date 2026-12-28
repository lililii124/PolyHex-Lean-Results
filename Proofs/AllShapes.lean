import UniformBands
import ControlledPatches

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical SJ LocalScheme Gluing.Counts
variable (A : ChartFamily Turns.roof) (B : ChartFamily (Prescribed.Tet TetPassage.v))
variable {T : Set FourNodes}

theorem all_tets (t : Tets T) :
    ∃ U, Tets U ∧
      ∀ {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q} (D : p.Charts) (z : Zoom),
      Conditioned A B T z D →
      ∀ i, ChartFamily.WithRows z U (patches D i) := by
  obtain ⟨U,hu,l,a,b⟩ := ChartFamily.row_bounds A B
  refine ⟨_,hu.union t,?_⟩
  intro K F q Q p D z h
  rintro ⟨i,k⟩
  fin_cases k <;> intro j
  · exact Or.inl (l z (D i).left (D i).l.positive (h.turns i false) j)
  · exact Or.inl (a z (D i).first (D i).a.positive (h.tubes i false) j)
  · exact Or.inl (b z (D i).last (D i).b.positive (h.tubes i true) j)
  · exact Or.inl (l z (D i).right (D i).r.positive (h.turns i true) j)
  · exact Or.inr (h.ordinary i false)
  · exact Or.inr (h.ordinary i true)

theorem all_weights {W : Set ℝ} (hw : Scalars W) :
    ∃ V, Scalars V ∧ W ⊆ V ∧
      ∀ {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q} (D : p.Charts),
      ∀ i, RangeSolver W V (patches D i).c (patches D i).ts := by
  obtain ⟨Y,y,pa⟩ := range_certify (c:=pyramidColor) hw legalPA coversPA
  obtain ⟨U,u,ta⟩ := range_certify (c:=passageColor 2) hw legalTA coversTA
  obtain ⟨V,v,tb⟩ := range_certify (c:=passageColor 3) hw legalTB coversTB
  let M := Y ∪ (U ∪ V)
  have sub : W ⊆ M := pa.1.trans subset_union_left
  have op : RangeSolver W M LocalScheme.Patch.singleColor LocalScheme.Patch.unitTable :=
    (show RangeSolver W W LocalScheme.Patch.singleColor LocalScheme.Patch.unitTable from
      ⟨Subset.rfl,fun _ a _ h => ⟨a,h,fun _ _ => rfl,by
        intro t ht p e
        have he : t = (0,1,2,3) := List.mem_singleton.mp ht
        subst t
        exact False.elim (by cases e)⟩⟩).mono sub
  have smallA : U ⊆ M := subset_union_left.trans subset_union_right
  have smallB : V ⊆ M := subset_union_right.trans subset_union_right
  refine ⟨M,y.union (u.union v),sub,?_⟩
  intro K F q Q p D
  rintro ⟨i,k⟩
  fin_cases k
  · exact pa.mono subset_union_left
  · exact ta.mono smallA
  · exact tb.mono smallB
  · exact pa.mono subset_union_left
  · exact op
  · exact op

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
