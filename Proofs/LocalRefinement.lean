import OrderedTables

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical Gluing.Counts RealWeights TileRule
open scoped BigOperators

variable {n : ℕ} {v : ℕ → X} {c : ℕ → ℕ} {ts : Table}
  {R : Set X} {Z : TileRule.Relation}

/-- The actual vertices of a retained or transported tetrahedral cover in table
order. These hypotheses involve no weights or hexahedral filling. -/
structure Placed (n : ℕ) (ts : Table) (C : TetCover ts.length R) (v : ℕ → X) : Prop where
  inj : InjOn v (Iio n)
  atRow : ∀ i, C.v i = v ∘ node (ts.get i)

def budget (c : ℕ → ℕ) (ts : Table) : ℕ := (ts.map (cost c)).sum

def ColorChart (n : ℕ) (v : ℕ → X) (c : ℕ → ℕ) (Z : TileRule.Relation) : Prop :=
  ∀ i < n, ∀ j < n, Z (v i) (v j) ↔ (c i == 1) = (c j == 1)

theorem chart (c : ℕ → ℕ) (inj : InjOn v (Iio n)) :
    ∃ Z, ColorChart n v c Z := by
  classical
  let b : X → Bool := fun x =>
    if hx : ∃ i < n, v i = x then c hx.choose == 1 else false
  have hit (i : ℕ) (hi : i < n) : b (v i) = (c i == 1) := by
    have m : ∃ j < n, v j = v i := ⟨i,hi,rfl⟩
    have e : m.choose = i := inj m.choose_spec.1 hi m.choose_spec.2
    simp only [b,dif_pos m,e]
  exact ⟨fun x y => b x = b y, fun i hi j hj => by
    change b (v i) = b (v j) ↔ _
    rw [hit _ hi,hit _ hj]⟩

theorem Placed.refine {C : TetCover ts.length R} (place : Placed n ts C v)
    (check : ∀ t ∈ ts, Checked n c t) (ok : Solvable arithmetic c ts)
    (lab : ColorChart n v c Z) (w : Weight) :
    ∃ g : Weight, (∀ E x, ¬ Touches n ts v (E,x) → g E x = w E x) ∧
      (∀ E x, x ∈ E → g E x = w E x) ∧
      ∃ L : HexFilling R (Fin (budget c ts)), C.Shows g Z L := by
  classical
  obtain ⟨g,off,fixed,ex⟩ := transport ok place.inj w
  let N (i : Fin ts.length) := cost c (ts.get i)
  have has (i : Fin ts.length) : ∃ L : HexFilling (Prescribed.Tet (C.v i)) (Fin (N i)),
      Ready g Z L (C.v i) := by
    have m := List.get_mem ts i.val i.isLt
    have f := check (ts.get i) m
    have a := C.rank i
    rw [place.atRow] at a ⊢
    refine ready g Z f a ?_ (ex _ m)
    exact fun j k => lab _ (f.2.1 j) _ (f.2.1 k)
  choose L fit using has
  let G := C.refined L fit
  let J := Σ i, Fin (N i)
  have total : Fintype.card J = budget c ts := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Fin.sum_univ_get' ts (cost c)
  let e := (Fintype.equivFinOfCardEq total).symm
  refine ⟨g,off,fixed,G.reindex e,?_⟩
  intro t ht hit a b
  exact LocalSplit.carried_mono (C.refined_mixed L fit t ht hit a b)
    (fun S h => (G.reindex_facet e S).mpr h)

end PolyHex.Prescribed.Unnumbered.LocalScheme
