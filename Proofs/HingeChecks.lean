import HingeRows

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {c : Coefficients C}

namespace Across

theorem names (m : Mesh K B C) : Nonempty (Geometry B C) := by
  choose H e using fun A : ↥C =>
    (hexCell_iff_unitCube A.val).mpr ⟨m.compact _ A.property,m.convex _ A.property,m.cube _ A.property⟩
  have cover (f : ↥B) : ∃ A : ↥C, body f.val ⊆ A.val := by
    obtain ⟨⟨A,h,fac⟩,_⟩ := (m.skin (body f.val)).mpr ⟨_,f.property,rfl⟩
    exact ⟨⟨A,h⟩,fac.1.2.2.2.1⟩
  choose F sub using cover
  refine ⟨⟨fun A => (H A).corner,fun A => ?_,F,sub⟩⟩
  rw [← e]
  exact (H A).vertices

theorem rows (m : Mesh K B C) : Nat.card (Row B C) ≤ 96*C.card + 4*B.card := by
  classical
  have h := bound m
  have n : Nat.card Corner = 8 := by
    simp only [Corner,Fintype.card_prod,Nat.card_eq_fintype_card,Fintype.card_bool]
  rw [Row,Nat.card_sum,Nat.card_prod,Nat.card_prod,n,Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin] at h ⊢
  omega

theorem checks_of_system (g : Geometry B C) (p : VertexSystem B c) :
    ∀ i, Test g c i := by
  have h (A u) : g.v A u ∈ A.val.extremePoints ℝ := by
    rw [g.vertices]
    exact mem_range_self _
  rintro (⟨e,b,u⟩|⟨f,j⟩)
  · cases b
    · exact p.le _ _ _ (h e.val.1 u)
    by_cases m : g.v e.val.2 u ∈ e.val.1.val
    · exact Or.inl ⟨m,p.le _ _ _ (h e.val.2 u)⟩
    exact Or.inr ⟨m,p.lt _ _ _ (h e.val.2 u) m⟩
  exact p.zero _ f.property j _ (g.side f (subset_convexHull ℝ _ (mem_range_self _)))

theorem facets_of_checks (g : Geometry B C) (h : ∀ i, Test g c i) : FacetSystem B c := by
  refine ⟨?_,?_,?_⟩
  · intro A D f x hx
    obtain ⟨u,rfl⟩ := (g.vertices D).subset hx
    rcases f with a|a
    · rcases h (.inl (⟨(A,D),a⟩,true,u)) with ⟨_,le⟩|⟨_,lt⟩
      · exact le
      exact lt.le
    exact h (.inl (⟨(D,A),a⟩,false,u))
  · intro A D f x hx miss
    obtain ⟨u,rfl⟩ := (g.vertices D).subset hx
    rcases h (.inl (⟨(A,D),f⟩,true,u)) with ⟨eq,_⟩|⟨_,lt⟩
    · exact (miss eq).elim
    exact lt
  intro v hv
  exact ⟨_,g.side ⟨v,hv⟩,fun j => h (.inr (⟨v,hv⟩,j))⟩

theorem test_iff (m : Mesh K B C) (cv : Convex ℝ K)
    (g : Geometry B C) (c : Coefficients C) :
    (∀ i, Test g c i) ↔ VertexSystem B c :=
  ⟨fun h => (facets_of_checks g h).global_system m cv,checks_of_system g⟩

theorem sparse (d : Domain K) (s : Surface K B) (cv : Convex ℝ K) (m : Mesh K B C) :
    ∃ g : Geometry B C, Nat.card (Row B C) ≤ 96*C.card + 4*B.card ∧
      ((∃ h, RegularLift K C h) ↔ ∃ c : Coefficients C, ∀ i, Test g c i) := by
  obtain ⟨g⟩ := names m
  refine ⟨g,rows m,?_⟩
  rw [vertex_iff m d s cv]
  exact exists_congr fun c => (test_iff m cv g c).symm

end Across

end PolyHex.Prescribed.Unnumbered.Lift
