import BoundedRules
import CommonExchange
namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical Gluing.Counts RealWeights TileRule SJ
variable {W V : Set ℝ} {n : ℕ} {v : ℕ → X} {c : ℕ → ℕ} {ts : Table}

theorem RangeSolver.transport (ok : RangeSolver W V c ts) (hv : InjOn v (Iio n))
    (w : Weight) (hw : Capped W w) : ∃ g : Weight, Capped V g ∧
    (∀ E x, ¬ Touches n ts v (E,x) → g E x = w E x) ∧
    (∀ E x, x ∈ E → g E x = w E x) ∧
    ∀ t ∈ ts, ∀ p, balance c t = some p → Four n p →
      exchange (data22 g (ordered v p)) := by
  classical
  let edges : Gluing.Counts.Edge → Weights.Pair Positive := fun e => ends w (v e.1) (v e.2)
  let a : Face → Positive := fun u => w (key v u).1 (key v u).2
  obtain ⟨h,cap,off,adm⟩ := ok.2 edges a (fun _ => ⟨hw _ _,hw _ _⟩) (fun _ => hw _ _)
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
  have lim : Capped V g := by
    intro E x
    unfold g
    split
    · exact cap _
    · exact ok.1 (hw _ _)
  refine ⟨g,lim,out,fixed,?_⟩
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

variable {I : Type} {b : I → Patch}

theorem RangeSolver.patch {B : Patch} (ok : RangeSolver W V B.c B.ts)
    (w : Weight) (hw : Capped W w) :
    ∃ g : Weight, Capped V g ∧ B.accepts g ∧
      (∀ E x, ¬ B.modified E x → g E x = w E x) ∧
      (∀ E x, x ∈ E → g E x = w E x) := by
  obtain ⟨g,h,u,e,m⟩ := ok.transport B.place.inj w hw
  exact ⟨g,h,m,u,e⟩

theorem common_range (sep : Separate b) (sub : W ⊆ V)
    (sol : ∀ i, RangeSolver W V (b i).c (b i).ts) (w : Weight) (hw : Capped W w) :
    ∃ g : Weight, Capped V g ∧ (∀ i, (b i).accepts g) ∧ (∀ E x, x ∈ E → g E x = w E x) ∧
      ∀ E x, (∀ i, Disjoint (convexHull ℝ (insert x E)) (interior (b i).R)) →
        g E x = w E x := by
  classical
  choose f lim a off fixed using fun i => (sol i).patch (B:=b i) w hw
  let g : Weight := fun E x =>
    if h : ∃ i, (b i).modified E x then f h.choose E x else w E x
  have all : Capped V g := by
    intro E x
    unfold g
    split
    · exact lim _ _ _
    · exact sub (hw _ _)
  refine ⟨g,all,fun i => (a i).congr ?_,?_,?_⟩
  · intro E e x m
    by_cases h : ∃ j, (b j).modified E x
    · have ei : h.choose = i := by
        by_contra ne
        exact sep.outside ne e m h.choose_spec
      exact (dif_pos h).trans (congrArg (fun j => f j E x) ei)
    · exact (dif_neg h).trans (off i E x (fun hh => h ⟨i,hh⟩)).symm
  · intro E x m
    unfold g
    split
    · exact fixed _ E x m
    · rfl
  · intro E x h
    apply dif_neg
    rintro ⟨j,m⟩
    obtain ⟨_,l,r⟩ := (b j).penetrates m
    exact disjoint_left.mp (h j) l r

end PolyHex.Prescribed.Unnumbered.LocalScheme
