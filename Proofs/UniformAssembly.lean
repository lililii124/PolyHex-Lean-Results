import AllShapes
import QualityOutput
import BandClosure
namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical SJ LocalScheme

theorem conditioned_fill (A : ChartFamily Turns.roof) (B : ChartFamily (Tet TetPassage.v))
    {T : Set FourNodes} (t : Tets T) :
    ∃ S, Shapes S ∧
      ∀ {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q} (D : p.Charts) (z : Zoom),
        Domain K → Conditioned A B T z D →
        ∃ M : Output Q, M.H = F/2 * 32216 ∧ QualityOutput S z M := by
  obtain ⟨U,u,rows⟩ := all_tets A B t
  obtain ⟨H,W,cH,cW,bands⟩ := bound_bands A B T
  obtain ⟨V,cV,sub,sol⟩ := all_weights cW
  obtain ⟨R,cR,hQ⟩ := orders u cV
  refine ⟨_,cH.union cR,?_⟩
  intro K F q Q p D z d ok
  have h := installed D d
  obtain ⟨band,cap⟩ := bands D z ok
  obtain ⟨L,lim,m⟩ := fill_quality (separate D d) (conforming D d) sub (sol D) hQ z
    (rows D z ok) (chart_colors D d) (Installed.referenceWeight (line D)) cap
  have sides : Installed.Presented (line D) L := by
    intro a b j t
    let v := (line D a).side b j t
    obtain ⟨col,face⟩ := actual D a
    obtain ⟨k,hk⟩ := face b j t
    have sub := (line D a).Y.side_range hk
    have fin : Tri v ⊆ region (patches D) :=
      hk.1.2.2.2.1.trans (((patches D (home a)).C.subset k).trans (subset_iUnion (fun l => (patches D l).R) (home a)))
    have spec (l) : tint D (v l) = (patches D (home a)).tone (v l) :=
      tint_at D d (LocalScheme.Patch.node_of_row (B := patches D (home a)) (k := k)
        (sub (mem_range_self l)))
    obtain ⟨s,c,e⟩ := col.mixed b j t
    apply m v ((line D a).Y.side_indep b j t)
      (h.skin (i := a) (b := b) (j := j) (t := t) fin) ⟨home a,k,sub⟩
    · rw [mono,spec,spec,s,c]
      decide
    · rw [mono,spec,spec,c,e]
  obtain ⟨M,num,hM⟩ := h.close_quality sides
    (fun i => (band i).mono (show H ⊆ H ∪ R from subset_union_left))
    (lim.mono subset_union_right)
  refine ⟨M,num.trans ?_,hM⟩
  rw [expense]
  simp only [BandId,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fin]
  omega

theorem uniform_on_frames (A : ChartFamily Turns.roof) (B : ChartFamily (Tet TetPassage.v))
    {T : Set FourNodes} (t : Tets T) :
    ∃ S, Shapes S ∧ ∀ {K : Set X} {B' : Finset Tuple} {q : ℕ}
      {Q : Grid K B'.card q} {p : Plan Q} (D : p.Charts) (z : Zoom),
      Lists Q B' → Domain K → B'.card % 2 = 0 → Conditioned A B T z D →
      ∃ C, Mesh K B' C ∧ C.card = 16108 * B'.card ∧ Controlled S z C := by
  obtain ⟨S,s,f⟩ := conditioned_fill A B t
  refine ⟨S,s,?_⟩
  intro K B' q Q p D z l d e h
  obtain ⟨M,num,g⟩ := f D z d h
  obtain ⟨C,m,k,_,hit⟩ := l.erase M.lattice
  refine ⟨C,m,k.trans (num.trans (by omega)),?_⟩
  intro Y hy
  obtain ⟨i,rfl⟩ := (hit _).mp hy
  exact ⟨M.mesh.cell i,rfl,g i⟩

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
