import ThreeShapes
import PatchFamily
namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical Gluing.Counts RealWeights TileRule SJ
variable {T U : Set FourNodes} {W : Set ℝ} {S : Set Nodes}
variable {n : ℕ} {v : ℕ → X} {c : ℕ → ℕ} {t : Row}

def AllOrders (T : Set FourNodes) (W : Set ℝ) (S : Set Nodes) : Prop :=
  ∃ U, (∀ (e : Fin 4 ≃ Fin 4) x, x ∈ T → x ∘ e ∈ U) ∧ Refinements U W S

theorem orders (ht : Tets T) (hw : Scalars W) : ∃ S, Shapes S ∧ AllOrders T W S := by
  obtain ⟨U,h,p⟩ := ht.permute
  obtain ⟨S,c,q⟩ := refinements h hw
  exact ⟨S,c,U,p,q⟩

theorem AllOrders.ready (h : AllOrders T W S) (z : Zoom) (g : Weight) (Z : TileRule.Relation)
    (cap : Capped W g) (sub : z.apply ∘ (v ∘ node t) ∈ T)
    (ok : Checked n c t) (ai : AffineIndependent ℝ (v ∘ node t))
    (lab : TileRule.Labels Z (v ∘ node t) (labels c t))
    (ex : ∀ p, balance c t = some p → Four n p → exchange (data22 g (ordered v p))) :
    ∃ L : HexFilling (LocalSplit.hull (v ∘ node t)) (Fin (cost c t)), Ready g Z L (v ∘ node t) ∧ Within S z L := by
  obtain ⟨U,pm,quality⟩ := h
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective (perm c t)
    (Finite.injective_iff_bijective.mp (fun {i j} => ok.1 i j))
  let a := (v ∘ node t) ∘ e
  have hi : AffineIndependent ℝ a := ai.comp_embedding e.toEmbedding
  have fill := quality z a hi (pm e _ sub) g cap
  have h : pattern n c t e (balance c t) := ok.2.2
  rw [← hull_permute _ e]
  suffices ∃ L : HexFilling (LocalSplit.hull a) (Fin (cost c t)),
      TileRule.Fits g L a (labels c t ∘ e) ∧ Within S z L by
    obtain ⟨L,f,k⟩ := this
    exact ⟨L,⟨labels c t,lab,(fits_permute e).mp f⟩,k⟩
  unfold cost
  cases b : balance c t with
  | some p =>
    rw [b] at h
    obtain ⟨q,vs,cs⟩ := h
    have va : a = ordered v p := by
      funext i
      change v (node t (e i)) = _
      rw [vs i]
      fin_cases i <;> rfl
    have eq : labels c t ∘ e = ![false,false,true,true] := funext cs
    have ew : exchange (data22 g a) := by rw [va]; exact ex p b q
    obtain ⟨L,sk,k⟩ := fill.1 ew
    rw [eq]
    exact ⟨L,fits22 (by decide) sk,k⟩
  | none =>
    rw [b] at h
    let d := labels c t (e 0)
    have eq : labels c t ∘ e = ![d,d,d,!d] := funext h
    rw [eq]
    obtain ⟨L,sk,k⟩ := fill.2
    exact ⟨L,fits31 (by cases d <;> decide) sk,k⟩

variable {Z : TileRule.Relation} {g : Weight}
theorem AllOrders.sized (hQ : AllOrders T W S) (z : Zoom) (B : Patch)
    (cap : Capped W g) (sub : ∀ i, z.apply ∘ B.C.v i ∈ T) (a : B.accepts g) (l : ColorChart B.n B.points B.c Z)
    (i : Fin B.ts.length) :
    ∃ L : HexFilling (Tet (B.C.v i)) (Fin (cost B.c (B.ts.get i))),
      Ready g Z L (B.C.v i) ∧ Within S z L := by
  have belong := sub i
  have m := List.get_mem B.ts i.val i.isLt
  have f := B.check (B.ts.get i) m
  have h := B.C.rank i
  rw [B.place.atRow] at h belong ⊢
  exact hQ.ready z g Z cap belong f h (fun j k => l _ (f.2.1 j) _ (f.2.1 k)) (a _ m)

end PolyHex.Prescribed.Unnumbered.LocalScheme
