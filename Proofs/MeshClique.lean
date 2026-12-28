import HubTriangles

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads HexSupport CubeExample
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}

/-- A clique in the graph of facet contacts of any prescribed mesh
has at most four cells. No convexity of the region is assumed. -/
theorem clique_bound (s : Surface K B) (m : Mesh K B C) (T : Finset ↥C)
    (full : ∀ A ∈ T, ∀ D ∈ T, A ≠ D → Neighbors A D) : T.card ≤ 4 := by
  classical
  by_contra! lt
  obtain ⟨A,a⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let R := T.erase A
  have size : R.card = T.card - 1 := Finset.card_erase_of_mem a
  have atR (U : ↥R) : U.val ≠ A ∧ U.val ∈ T := Finset.mem_erase.mp U.property
  have hit (U : ↥R) := full A a _ (atR U).2 (atR U).1.symm
  obtain ⟨p,⟨P⟩,face⟩ := facets m A
  choose f eq using fun U : ↥R => face U.val (hit U)
  have inj : Function.Injective (fun U : ↥R => axis (f U)) := by
    intro U V same
    by_contra n
    have uv : U.val ≠ V.val := fun w => n (Subtype.ext w)
    have diff : f U ≠ f V := by
      intro e
      exact uv (different s m (hit U) (hit V)
        ((eq U).symm.trans ((congrArg (sideBody p) e).trans (eq V))))
    obtain ⟨W,w,t⟩ : ∃ W ∈ R, W ∉ ({U.val,V.val} : Finset ↥C) := by
      by_contra! no
      have z := Finset.card_le_card (show R ⊆ {U.val,V.val} from fun X h => no X h)
      rw [Finset.card_pair uv] at z
      omega
    have i := Finset.mem_erase.mp w
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at t
    have tr := four_touch s m (hit U) (hit V) (full _ a _ i.2 i.1.symm)
      (full _ (atR U).2 _ (atR V).2 uv)
      (full _ (atR U).2 _ i.2 (Ne.symm t.1)) (full _ (atR V).2 _ i.2 (Ne.symm t.2))
    exact (hit_axis P (eq U) (eq V) diff).mp tr same
  have c := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_fin] at c
  omega

end PolyHex.Prescribed.Unnumbered.Lift.Across
