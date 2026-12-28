import PlacedChart

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical

/-- One transported table. P is the coarse convex cell and R its closed
remainder, which may be nonconvex. -/
structure Patch where
  P : Set X
  R : Set X
  sub : R ⊆ P
  cv : Convex ℝ P
  n : ℕ
  c : ℕ → ℕ
  ts : Table
  points : ℕ → X
  C : TetCover ts.length R
  place : Placed n ts C points
  check : ∀ t ∈ ts, Checked n c t
  solver : Solvable RealWeights.arithmetic c ts
  all : usesAll n ts = true

namespace Patch
variable (B : Patch)

def modified (E : Set X) (x : X) := Touches B.n B.ts B.points (E,x)

theorem vertex (i : ℕ) (h : i < B.n) : B.points i ∈ B.P :=
  B.sub (B.place.within B.all h)

theorem independent {u : Face} (h : Proper B.n u) {i : Fin B.ts.length}
    (m : incident u (B.ts.get i) = true) :
    AffineIndependent ℝ ![B.points u.2,B.points u.1.1,B.points u.1.2] := by
  simp only [incident,Bool.and_eq_true] at m
  have mem (x : ℕ) (hx : (vertices (B.ts.get i)).contains x = true) :
      B.points x ∈ range (B.C.v i) := by
    rw [B.place.atRow]
    obtain ⟨j,hj⟩ := row_mem (t := B.ts.get i) (x := x) (by simpa using hx)
    exact ⟨j,congrArg B.points hj⟩
  obtain ⟨j,hj⟩ := mem _ m.2
  obtain ⟨k,hk⟩ := mem _ m.1.1
  obtain ⟨l,hl⟩ := mem _ m.1.2
  obtain ⟨a,b,s,d,e⟩ := h
  have ab := a.trans b
  have jk : j ≠ k := fun z =>
    d (B.place.inj ab s (hk.symm.trans ((congrArg (B.C.v i) z.symm).trans hj)))
  have jl : j ≠ l := fun z =>
    e (B.place.inj b s (hl.symm.trans ((congrArg (B.C.v i) z.symm).trans hj)))
  have kl : k ≠ l := fun z =>
    a.ne (B.place.inj ab b (hk.symm.trans ((congrArg (B.C.v i) z).trans hl)))
  let f : Fin 3 → Fin 4 := ![j,k,l]
  have inj : Function.Injective f := by
    intro r t
    fin_cases r <;> fin_cases t <;> simp [f,jk,jl,kl,jk.symm,jl.symm,kl.symm]
  have eq : ![B.points u.2,B.points u.1.1,B.points u.1.2] = B.C.v i ∘ f := by
    funext r
    fin_cases r
    · exact hj.symm
    · exact hk.symm
    · exact hl.symm
  rw [eq]
  exact (B.C.rank i).comp_embedding (⟨f,inj⟩ : Fin 3 ↪ Fin 4)

/-- The convex hull of every key that can be changed contains an interior
point of this remainder. This restricts the support of every adjustment. -/
theorem penetrates {E : Set X} {x : X} (h : B.modified E x) :
    ∃ y ∈ convexHull ℝ (insert x E), y ∈ interior B.R := by
  obtain ⟨u,good,touch,eq⟩ := h
  obtain ⟨i,j,ne,a,b⟩ := B.place.inside touch
  let t : Fin 3 → X := ![B.points u.2,B.points u.1.1,B.points u.1.2]
  have e : key B.points u = (({t 1,t 2} : Set X),t 0) := rfl
  have hit : Tri t ⊆ Tet (B.C.v i) := B.place.contains_triangle e a
  have miss := shared (B.independent good a) ne hit (B.place.contains_triangle e b)
  obtain ⟨y,hy,inside⟩ := not_subset.mp miss
  have ex : x = t 0 := congrArg Prod.snd (eq.symm.trans e)
  have ep : E = {t 1,t 2} := congrArg Prod.fst (eq.symm.trans e)
  refine ⟨y,?_,Classical.byContradiction fun out => inside ⟨subset_closure (B.C.subset i (hit hy)),out⟩⟩
  rw [ex,ep,← LocalSplit.branch_tri]
  have et : ![t 0,t 1,t 2] = t := by funext k; fin_cases k <;> rfl
  rw [et]
  exact hy

end Patch
end PolyHex.Prescribed.Unnumbered.LocalScheme
