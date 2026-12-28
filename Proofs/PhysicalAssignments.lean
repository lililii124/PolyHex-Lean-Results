import LocalScheme
import WeightedHalfFit

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical Gluing.Counts RealWeights TileRule
noncomputable section

abbrev Table := List Gluing.Counts.Tet
abbrev Key := Set X × X

def key (v : ℕ → X) (u : Face) : Key := ({v u.1.1,v u.1.2},v u.2)

def Proper (n : ℕ) (u : Face) : Prop :=
  u.1.1 < u.1.2 ∧ u.1.2 < n ∧ u.2 < n ∧ u.1.1 ≠ u.2 ∧ u.1.2 ≠ u.2

def Touches (n : ℕ) (ts : Table) (v : ℕ → X) (q : Key) : Prop :=
  ∃ u : Face, Proper n u ∧ Inside ts u ∧ key v u = q

def Four (n : ℕ) (p : Cell) : Prop :=
  Proper n (p.1,p.2.1) ∧ Proper n (p.1,p.2.2) ∧
  Proper n (p.2,p.1.1) ∧ Proper n (p.2,p.1.2)

def ordered (v : ℕ → X) (p : Cell) : LocalSplit.Tet :=
  ![v p.1.1,v p.1.2,v p.2.1,v p.2.2]

variable {n : ℕ} {v : ℕ → X} {c : ℕ → ℕ} {ts : Table}

theorem key_unique (hv : InjOn v (Iio n)) : InjOn (key v) {u | Proper n u} := by
  rintro ⟨⟨a,b⟩,x⟩ ⟨ab,bn,xn,_,_⟩ ⟨⟨i,j⟩,y⟩ ⟨ij,jn,yn,_,_⟩ eq
  change a < b at ab
  change i < j at ij
  change b < n at bn
  change j < n at jn
  have an : a < n := lt_trans ab bn
  have ni : i < n := lt_trans ij jn
  have xy : x = y := hv xn yn (congrArg Prod.snd eq)
  have p : ({v a,v b} : Set X) = {v i,v j} := congrArg Prod.fst eq
  rcases pair_eq_pair_iff.mp p with ⟨ai,bj⟩|⟨aj,bi⟩
  · exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (hv an ni ai) (hv bn jn bj)) xy
  · have h : b < a := by rw [hv bn ni bi,hv an jn aj]; exact ij
    exact False.elim (lt_asymm ab h)

theorem key_outside (hv : InjOn v (Iio n)) {u : Face} (h : Proper n u) :
    (key v u).2 ∉ (key v u).1 := by
  obtain ⟨a,b,s,d,e⟩ := h
  intro m
  rcases mem_insert_iff.mp m with x|y
  · exact d (hv (lt_trans a b) s x.symm)
  · exact e (hv b s (mem_singleton_iff.mp y).symm)

theorem transport (ok : Solvable arithmetic c ts) (hv : InjOn v (Iio n))
    (w : Weight) : ∃ g : Weight,
    (∀ E x, ¬ Touches n ts v (E,x) → g E x = w E x) ∧
    (∀ E x, x ∈ E → g E x = w E x) ∧
    ∀ t ∈ ts, ∀ p, balance c t = some p → Four n p →
      exchange (data22 g (ordered v p)) := by
  classical
  let edges : Edge → Weights.Pair Positive := fun e => ends w (v e.1) (v e.2)
  let a : Face → Positive := fun u => w (key v u).1 (key v u).2
  obtain ⟨h,off,adm⟩ := ok edges a
  let g : Weight := fun E x =>
    if m : Touches n ts v (E,x) then h m.choose else w E x
  have out (E x) (m : ¬ Touches n ts v (E,x)) : g E x = w E x := dif_neg m
  have fixed (E x) (m : x ∈ E) : g E x = w E x := by
    apply out
    rintro ⟨u,hu,_,e⟩
    exact key_outside hv hu (by rw [e]; exact m)
  have sing (u) (hu : Proper n u) : g (key v u).1 (key v u).2 = h u := by
    by_cases m : Touches n ts v (key v u)
    · have eq : m.choose = u := key_unique hv m.choose_spec.1 hu m.choose_spec.2.2
      exact (dif_pos m).trans (congrArg h eq)
    · exact (out _ _ m).trans (off u (fun l => m ⟨u,hu,l,rfl⟩)).symm
  have ez (x y) : ends g x y = ends w x y := by
    unfold ends
    rw [fixed {x,y} x (by simp),fixed {x,y} y (by simp)]
  refine ⟨g,out,fixed,?_⟩
  intro t ht p hp f
  have dp : data22 g (ordered v p) = piece edges h p := by
    obtain ⟨l,r,s,d⟩ := f
    exact congrArg₂ (fun i j : Weights.Pair Positive × Weights.Pair Positive =>
        Weights.Piece.mk i.1 i.2 j.1 j.2)
      (congrArg₂ Prod.mk (ez (v p.1.1) (v p.1.2)) (ez (v p.2.1) (v p.2.2)))
      (congrArg₂ Prod.mk
        (congrArg₂ Weights.Pair.mk (sing _ l) (sing _ r))
        (congrArg₂ Weights.Pair.mk (sing _ s) (sing _ d)))
  rw [dp]
  exact (exchange_iff _).mp (adm t ht p hp)

end
end PolyHex.Prescribed.Unnumbered.LocalScheme
