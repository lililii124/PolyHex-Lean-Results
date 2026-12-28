import ZonoMesh

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
open Set Cubical BoundaryQuads
noncomputable section
open scoped Classical
variable {n : ℕ} (D : Data n) {w : Params n} {B : Finset Tuple}

theorem region_plane (g : D.generic w) {f q : Triple n}
    (e : D.region w f = D.region w q) : D.plane w q = D.plane w f := by
  have hit (x) (h : x ∈ D.region w f) :
      D.level w (D.plane w q) x = D.level w (D.plane w f) x :=
    le_antisymm (((D.belongs g f).mp h).2 q)
      (((D.belongs g q).mp (e ▸ h)).2 f)
  have z := hit (D.base w f) ⟨0,left_mem_Icc.mpr (fun _ => zero_le_one),by simp⟩
  apply D.unique_plane
  intro i
  have m : Pi.single i (1:ℝ) ∈ CubeExample.cube := by
    constructor <;> intro j <;> by_cases h : j = i <;> simp [h,Pi.single_apply]
  have r := hit (D.base w f + D.edge (f i)) ⟨_,m,congrArg (D.base w f + ·) (D.axis_edge f i)⟩
  rw [level,level,add_sub_right_comm, map_add, map_add, D.exact_on] at r
  unfold level at z
  linarith only [z,r]

theorem permute (g : D.generic w) (f q : Triple n) :
    D.region w f = D.region w q ↔ range f = range q := by
  constructor
  · intro h
    ext j
    rw [← D.gain_zero g f,← D.gain_zero g q,D.region_plane g h]
  intro h
  have e : D.plane w q = D.plane w f := by
    apply D.unique_plane
    intro i
    obtain ⟨j,u⟩ : f i ∈ range q := by rw [← h]; exact mem_range_self i
    rw [← u,D.exact_on]
  ext x
  rw [D.belongs g,D.belongs g,Best,Best,e]

theorem cell_count (g : D.generic w) : (D.cells w).card = Nat.choose n 3 := by
  let T := (Finset.univ : Finset (Fin n)).powersetCard 3
  have rep (U) (h : U ∈ T) : ∃ f : Triple n, ∀ j, j ∈ range f ↔ j ∈ U :=
    name_three (Finset.mem_powersetCard.mp h).2
  choose F hF using rep
  have eq : T.card = Nat.choose n 3 := by simp [T,Finset.card_powersetCard]
  rw [← eq]
  symm
  refine Finset.card_bij (fun U h => D.region w (F U h))
    (fun U h => (D.listed _).mpr ⟨_,rfl⟩) ?_ ?_
  · intro U h V m e
    have k := (D.permute g _ _).mp e
    ext j
    rw [← hF _ h,← hF _ m,k]
  · intro A a
    obtain ⟨f,rfl⟩ := (D.listed _).mp a
    let U := Finset.univ.image f
    have m : U ∈ T := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
      simp [U, Finset.card_image_of_injective _ f.injective]⟩
    refine ⟨U,m,(D.permute g _ _).mpr ?_⟩
    ext j
    rw [hF U m]
    simp [U,Set.mem_range]

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
