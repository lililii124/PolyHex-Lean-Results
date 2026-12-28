import ActualPanels

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {P : Set X} {B : Finset Tuple} {C : Finset (Set X)} {h : X → ℝ}

theorem negative_many (a : Admissible P B) (m : Mesh P B C) (r : RegularLift P C h)
    (more : 6 < B.card) : Negative P h := by
  rcases degenerate_or_negative a.1 r with f|n
  · have inc := flat_cell a.1 m r f
    obtain ⟨c,e⟩ := (hexCell_iff_unitCube _).mpr ⟨m.compact _ inc,m.convex _ inc,m.cube _ inc⟩
    obtain ⟨_,G,l⟩ := a.2.1.grid
    have exists_side (i) : ∃ j, HexSupport.sideBody c.corner j = (G.quad i).body := by
      apply (c.facet_iff _).mp
      rw [e]
      exact (a.2.2.2.2 _).mpr ((l.match_face _).mpr ⟨i,rfl⟩)
    choose k b using exists_side
    have inj : Function.Injective k := by
      intro i j eq
      exact G.unique ((b i).symm.trans ((congrArg _ eq).trans (b j)))
    have le := Fintype.card_le_of_injective k inj
    rw [Fintype.card_fin,Fintype.card_fin] at le
    exact (not_le.mpr more le).elim
  exact n

theorem one_panel (a : Admissible P B) (r : RegularLift P C h) (n : Negative P h)
    {A F G : Set X} (u : A ∈ C) (f : Facet P F) (g : Facet P G)
    (sub : F ⊆ A) (inc : G ⊆ A) : F = G := by
  obtain ⟨l,b,lo,e⟩ := r.supports A u
  let T := equalizer P l (fun _ => 0)
  have t : Convex ℝ T ∧ IsExtreme ℝ P T :=
    View.Sight.tie b zero_aff a.2.2.1 (fun _ k => (lo _ k).trans (nonpositive r n k))
  have contains {S} (hS : Facet P S) (s : S ⊆ A) : S ⊆ T := by
    intro x hx
    have mem := hS.1.2.2.2.1 hx
    have bd : x ∈ frontier P := ⟨subset_closure mem,fun k =>
      hS.1.2.1 (FacetGeometry.extreme_interior hS.1.2.2.2 k hx)⟩
    exact ⟨mem,((e.symm.subset (s hx)).2).symm.trans (r.boundary _ bd)⟩
  have p : ProperFace P T := by
    refine ⟨f.1.1.mono (contains f sub),?_,t⟩
    intro he
    obtain ⟨x,k⟩ := interior_point a.1
    have hl : l x = 0 := (he.symm.subset (interior_subset k)).2
    exact not_le.mpr (n x k) (hl.symm.trans_le (lo x (interior_subset k)))
  exact (f.2 _ p (contains f sub)).trans (g.2 _ p (contains g inc)).symm

theorem many_cells (a : Admissible P B) (m : Mesh P B C) (r : RegularLift P C h)
    (more : 6 < B.card) : B.card ≤ C.card := by
  obtain ⟨_,G,l⟩ := a.2.1.grid
  have orig (i) := (l.match_face (G.quad i).body).mpr ⟨i,rfl⟩
  have f (i) := (a.2.2.2.2 _).mpr (orig i)
  have cell (i) : ∃ A : ↥C, (G.quad i).body ⊆ A.val := by
    obtain ⟨⟨A,b,e⟩,_⟩ := (m.skin _).mpr (orig i)
    exact ⟨⟨A,b⟩,e.1.2.2.2.1⟩
  choose owner sub using cell
  have inj : Function.Injective owner := by
    intro i j e
    have t : (G.quad j).body ⊆ (owner i).val := by rw [e]; exact sub j
    exact G.unique (one_panel a r (negative_many a m r more) (owner i).property
      (f i) (f j) (sub i) t)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective owner inj

theorem new_corner (a : Admissible P B) (m : Mesh P B C) (r : RegularLift P C h)
    (more : 6 < B.card) {A} (u : A ∈ C) : ∃ x ∈ A.extremePoints ℝ, x ∈ interior P := by
  obtain ⟨c,e⟩ := (hexCell_iff_unitCube _).mpr ⟨m.compact _ u,m.convex _ u,m.cube _ u⟩
  obtain ⟨l,b,_,v⟩ := r.supports A u
  have k : A ⊆ P := within m u
  by_contra! miss
  have zero (i) : (0:ℝ) ≤ l (c.corner i) := by
    have hit : c.corner i ∈ A.extremePoints ℝ := by rw [← e]; exact c.extreme i
    have bd : c.corner i ∈ frontier P := ⟨subset_closure (k hit.1),miss _ hit⟩
    exact ((r.boundary _ bd).symm.trans (v.symm.subset hit.1).2).le
  obtain ⟨x,hx⟩ := m.full u
  have le := (from_vertices zero_aff b c zero).1 x (e.symm.subset (interior_subset hx))
  exact not_le.mpr (negative_many a m r more x (interior_mono k hx))
    (le.trans_eq (v.symm.subset (interior_subset hx)).2.symm)

end PolyHex.Prescribed.Unnumbered.Lift
