import SwitchCones

namespace PolyHex.Prescribed.Unnumbered.Switch
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)
  (δ : Fin F → Bool)

abbrev Key := (Fin F × Bool) ⊕ p.Leftover

def owner : Key p → p.Index := Sum.elim (fun a => Sum.inl a.1) Sum.inr

def verts : Key p → Fin 4 → X :=
  Sum.elim (rays Q δ z) (fun i => r.vertices i.val)

theorem rank (a : Key p) : AffineIndependent ℝ (verts p δ a) := by
  rcases a with ⟨f,b⟩|i
  · exact rays_full p δ f b
  exact r.independent i.val

theorem cone (f : Fin F) (b : Bool) :
    Tet (verts p δ (.inl (f,b))) = peak (z f) (Q.triangle δ (f,b)) := rays_tet δ f b

theorem sub (a : Key p) : Tet (verts p δ a) ⊆ p.region (owner p a) := by
  rcases a with ⟨f,b⟩|i
  · rw [cone]
    exact convexHull_mono (insert_subset_insert (halfQuad_subset _ _ _))
  exact Subset.rfl

theorem cover (x : X) : x ∈ K ↔ ∃ a, x ∈ Tet (verts p δ a) := by
  rw [p.cover]
  constructor
  · rintro ⟨(f|i),h⟩
    · obtain ⟨b,hb⟩ := (peak_quad Q δ f (z f) x).mp h
      exact ⟨.inl (f,b),(cone p δ f b).symm.subset hb⟩
    exact ⟨.inr i,h⟩
  rintro ⟨a,h⟩
  exact ⟨_,sub p δ a h⟩

theorem nodup : Function.Injective (fun a => Tet (verts p δ a)) := by
  intro a b eq
  have hi : (interior (Tet (verts p δ a))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      ((rank p δ a).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]))
  obtain ⟨x,h⟩ := hi
  have e := p.private_point (owner p a) x (interior_mono (sub p δ a) h)
    (owner p b) (sub p δ b (eq.subset (interior_subset h)))
  rcases a with ⟨f,c⟩|i <;> rcases b with ⟨g,d⟩|j
  · have ge : g = f := Sum.inl.inj e
    subst g
    change Tet (verts p δ (.inl (f,c))) = Tet (verts p δ (.inl (f,d))) at eq
    rw [cone,cone] at eq
    apply congrArg Sum.inl
    apply Q.triangle_injective δ
    apply Subset.antisymm
    · exact fun x m => (on_base p δ f d (halfQuad_subset _ _ _ m)).mp
        (eq.subset (peak_base _ _ m))
    exact fun x m => (on_base p δ f c (halfQuad_subset _ _ _ m)).mp
      (eq.symm.subset (peak_base _ _ m))
  · cases e
  · cases e
  exact congrArg Sum.inr (Sum.inr.inj e.symm)

end PolyHex.Prescribed.Unnumbered.Switch
