import ZonoCount
import BoundaryHeights

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
open Set Cubical BoundaryQuads
noncomputable section
open scoped Classical
variable {n : ℕ} (D : Data n) {x : X} {w : Params n} {B : Finset Tuple}

theorem coherent (a : Admissible D.solid B) (g : D.generic w) :
    ∃ h, Coherent D.solid (D.cells w) h := by
  have ne : (Finset.univ : Finset (Triple n)).Nonempty := ⟨D.first,Finset.mem_univ _⟩
  let h := fun y => Finset.univ.sup' ne (fun f => D.floorPlane w f y)
  have major (f y) : D.floorPlane w f y ≤ h y :=
    Finset.le_sup' (fun q => D.floorPlane w q y) (Finset.mem_univ f)
  have hit (f y) (hy : y ∈ D.region w f) : h y = D.floorPlane w f y :=
    le_antisymm (Finset.sup'_le ne _ (fun q _ => ((D.belongs g _).mp hy).2 q)) (major f y)
  have aff (f) : Aff (D.floorPlane w f) := D.level_aff w _
  have aux (s : Finset (Triple n)) (b : s.Nonempty) :
      Continuous (fun y => s.sup' b (fun f => D.floorPlane w f y)) := by
    induction s using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty b).elim
    | @insert f s _ ih =>
      by_cases m : s.Nonempty
      · simp only [Finset.sup'_insert m]
        exact (aff f).1.max (ih m)
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp m
        simp only [insert_emptyc_eq, Finset.sup'_singleton]
        exact (aff f).1
  have cont : Continuous h := aux _ ne
  refine ⟨h,cont.continuousOn,⟨a.2.2.1,?_⟩,?_⟩
  · intro x _ y _ α β ha hb e
    apply Finset.sup'_le ne
    intro f _
    rw [(aff f).2 x y α β e]
    exact add_le_add (mul_le_mul_of_nonneg_left (major f x) ha)
      (mul_le_mul_of_nonneg_left (major f y) hb)
  intro A b
  obtain ⟨f,rfl⟩ := (D.listed _).mp b
  refine ⟨_,aff f,fun y _ => major f y,?_⟩
  ext y
  exact ⟨fun k => D.best_mem g k.1 (fun j => (major j y).trans_eq k.2),
    fun k => ⟨D.sub _ _ k,hit f y k⟩⟩

theorem solve (a : Admissible D.solid B) :
    (∃ C h, Mesh D.solid B C ∧ Coherent D.solid C h ∧ C.card = Nat.choose n 3) ∧
    (∃ C h, Mesh D.solid B C ∧ RegularLift D.solid C h ∧ C.card ≤ Nat.choose n 3 + B.card) ∧
    ∃ Q, Almost D.solid Q ∧ Nat.card (View.Side D.solid Q) ≤ Nat.choose n 3 + B.card := by
  obtain ⟨w,g⟩ := D.choose_height
  have m := D.mesh a g
  obtain ⟨h,r⟩ := D.coherent a g
  obtain ⟨C,f,t,v,b⟩ := Coherent.level a m r
  obtain ⟨Q,s,q⟩ := Coherent.side_bound a m r
  rw [D.cell_count g] at b q
  exact ⟨⟨_,_,m,r,D.cell_count g⟩,⟨_,_,t,v,b⟩,Q,s,q⟩

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
