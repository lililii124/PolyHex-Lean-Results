import SweepTags
import SweepThird

namespace PolyHex.Prescribed.Unnumbered.Sweep
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {t : Refined Q diag T} {v x y z : X} {j : Fin F × Bool}

theorem range_cost {α β : Type} [Fintype α] (f : α → β) :
    (range f).ncard ≤ Fintype.card α := by
  classical
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective (fun a => (⟨f a,mem_range_self a⟩ : ↥(range f)))
    (fun ⟨_,x,e⟩ => ⟨x,Subtype.ext e⟩)

theorem supply (t : Refined Q diag T) (j : Fin F × Bool)
    (D : Chart (Q.triangle diag j) (nodes t j)) (a : (x,y) ∈ arcs t j) :
    ∃ p ∈ nodes t j, ∃ b, (∃ i, D.Hits p b (Tet (t.vertices i))) ∧
      ∀ k, D.Hits p b (Tet (t.vertices k)) → x ∈ range (t.vertices k) ∧ y ∈ range (t.vertices k) := by
  obtain ⟨i,z,c,u,h,l,r⟩ := third a
  have cy : y ∈ nodes t j := ⟨a.2.2,i,u⟩
  obtain ⟨p,m,b,q,g⟩ := charge D (t:=t) (i:=i) ⟨a.1.1,c⟩ ⟨a.2.2,u⟩ h a.1 cy
    ⟨h.1,i,h.2⟩ a.2.1.2.2.symm l r
  exact ⟨p,m,b,⟨i,q⟩,fun k f => ⟨t.transfer_vertex c k (g k f (Or.inl rfl)),
    t.transfer_vertex u k (g k f (Or.inr (Or.inl rfl)))⟩⟩

theorem planar_budget (t : Refined Q diag T) (j : Fin F × Bool) :
    (arcs t j).Finite ∧ (arcs t j).ncard ≤ 32 * (nodes t j).ncard := by
  classical
  have c : Nonempty (Chart (Q.triangle diag j) (nodes t j)) := by
    have eq : Q.triangle diag j = Tri (halfTriple (Q.quad j.1) (diag j.1) j.2) :=
      (half_hull _ _ _).symm
    rw [eq]
    exact coordinates (half_independent _ _ _) (finite_nodes t j)
  obtain ⟨D⟩ := c
  letI := (finite_nodes t j).fintype
  let I := {a : ↥(nodes t j) × Bool // ∃ i, D.Hits a.1.val a.2 (Tet (t.vertices i))}
  choose f g using fun a : I => a.property
  let P : I × Fin 4 × Fin 4 → X × X :=
    fun k => (t.vertices (f k.1) k.2.1,t.vertices (f k.1) k.2.2)
  have cover : arcs t j ⊆ range P := by
    rintro ⟨x,y⟩ a
    obtain ⟨p,m,b,h,u⟩ := supply t j D a
    let k : I := ⟨(⟨p,m⟩,b),h⟩
    obtain ⟨⟨r,l⟩,s,e⟩ := u _ (g k)
    exact ⟨(k,r,s),Prod.ext l e⟩
  refine ⟨(finite_range P).subset cover,(ncard_le_ncard cover (finite_range P)).trans
    ((range_cost P).trans ?_)⟩
  have bound : Fintype.card I ≤ Fintype.card (↥(nodes t j) × Bool) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at bound ⊢
  omega

end PolyHex.Prescribed.Unnumbered.Sweep
