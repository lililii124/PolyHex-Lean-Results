import FreeMaximum

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {L : ↥C → X → ℝ}

namespace Across
variable {c : Coefficients C}

/-- Boundary rows are omitted. A solution need not level this particular mesh. -/
theorem rise_of_checks (m : Mesh K B C) (g : Geometry B C) (pass : ∀ i, FreeTest g c i) :
    Rise c.eval := by
  have cell (D : ↥C) : ∃ v : HexCell, v.body = D.val :=
    (hexCell_iff_unitCube _).mpr ⟨m.compact _ D.property,m.convex _ D.property,m.cube _ D.property⟩
  have forward (A D : ↥C) (f : Facet A.val (A.val ∩ D.val)) (x) (hx : x ∈ D.val) :
      c.eval A x ≤ c.eval D x ∧ (x ∉ A.val → c.eval A x < c.eval D x) := by
    obtain ⟨v,e⟩ := cell D
    have row (u) : c.eval A (v.corner u) ≤ c.eval D (v.corner u) ∧
        (v.corner u ∉ A.val → c.eval A (v.corner u) < c.eval D (v.corner u)) := by
      obtain ⟨k,eq⟩ := (g.vertices D).subset (show v.corner u ∈ D.val.extremePoints ℝ by
        rw [← e]; exact v.extreme u)
      rw [← eq]
      rcases pass (⟨(A,D),f⟩,true,k) with ⟨hit,le⟩|⟨_,lt⟩
      · exact ⟨le,fun miss => (miss hit).elim⟩
      exact ⟨lt.le,fun _ => lt⟩
    rw [← e] at hx
    exact ⟨(from_vertices (c.aff A) (c.aff D) v (fun u => (row u).1)).1 x hx,
      strict_from_vertices (c.aff A) (c.aff D) v (m.convex _ A.property)
        (fun u => (row u).1) (fun u => (row u).2) hx⟩
  refine ⟨c.aff,?_,fun A D f x hx => (forward A D f x hx).2⟩
  intro A D f x hx
  apply le_antisymm (forward A D f x hx.2).1
  obtain ⟨v,e⟩ := cell A
  suffices ∀ u, c.eval D (v.corner u) ≤ c.eval A (v.corner u) from
    (from_vertices (c.aff D) (c.aff A) v this).1 x (e.symm.subset hx.1)
  intro u
  obtain ⟨k,eq⟩ := (g.vertices A).subset (show v.corner u ∈ A.val.extremePoints ℝ by
    rw [← e]; exact v.extreme u)
  rw [← eq]
  exact pass (⟨(A,D),f⟩,false,k)

theorem checks_of_coherent (m : Mesh K B C) (g : Geometry B C)
    {h : X → ℝ} (r : Coherent K C h) : ∃ c : Coefficients C, ∀ i, FreeTest g c i := by
  choose l a sup eq using fun A : ↥C => r.supports A.val A.property
  choose R b rep using fun A => affine_row (a A)
  let c : Coefficients C := ⟨R,b⟩
  have ev (A x) : l A x = c.eval A x := rep A x
  have matchA (A : ↥C) (x) (hx : x ∈ A.val) : h x = l A x := ((eq A).symm.subset hx).2
  have inside (A : ↥C) (u) : g.v A u ∈ A.val :=
    (show g.v A u ∈ A.val.extremePoints ℝ by rw [g.vertices]; exact mem_range_self _).1
  have cmp (A D : ↥C) (u) : c.eval A (g.v D u) ≤ c.eval D (g.v D u) ∧
      (g.v D u ∉ A.val → c.eval A (g.v D u) < c.eval D (g.v D u)) := by
    rw [← ev,← ev,← matchA D _ (inside D u)]
    have k := within m D.property (inside D u)
    exact ⟨sup A _ k,fun out => lt_of_le_of_ne (sup A _ k)
      (fun e => out ((eq A).subset ⟨k,e.symm⟩))⟩
  refine ⟨c,?_⟩
  rintro ⟨j,_|_,u⟩
  · exact (cmp j.val.2 j.val.1 u).1
  by_cases h : g.v j.val.2 u ∈ j.val.1.val
  · exact Or.inl ⟨h,(cmp j.val.1 j.val.2 u).1⟩
  exact Or.inr ⟨h,(cmp j.val.1 j.val.2 u).2 h⟩

theorem free_rows (m : Mesh K B C) : Nat.card (FreeRow C) ≤ 96*C.card := by
  classical
  have h := bound m
  have n : Nat.card Corner = 8 := by
    simp only [Corner,Fintype.card_prod,Nat.card_eq_fintype_card,Fintype.card_bool]
  rw [FreeRow,Nat.card_prod,Nat.card_prod,n]
  simp only [Nat.card_eq_fintype_card,Fintype.card_bool,Fintype.card_coe] at h ⊢
  omega

theorem free_sparse (d : Domain K) (cv : Convex ℝ K) (m : Mesh K B C) :
    ∃ g : Geometry B C, Nat.card (FreeRow C) ≤ 96*C.card ∧
      ((∃ h, Coherent K C h) ↔ ∃ c : Coefficients C, ∀ i, FreeTest g c i) := by
  obtain ⟨g⟩ := names m
  exact ⟨g,free_rows m,fun ⟨_,r⟩ => checks_of_coherent m g r,
    fun ⟨_,p⟩ => (rise_of_checks m g p).realize m cv d⟩

end Across

end PolyHex.Prescribed.Unnumbered.Lift
