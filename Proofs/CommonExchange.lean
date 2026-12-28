import WeightSupport

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical RealWeights TileRule

namespace Patch
variable (B : Patch)

def accepts (w : Weight) : Prop :=
  ∀ t ∈ B.ts, ∀ p, balance B.c t = some p → Four B.n p →
    exchange (data22 w (ordered B.points p))

theorem accepts.congr {B : Patch} {f g : Weight} (h : B.accepts f)
    (eq : ∀ E ⊆ B.P, ∀ x ∈ B.P, g E x = f E x) : B.accepts g := by
  intro t ht p hp q
  have all : ∀ i, ordered B.points p i ∈ B.P := by
    have a := q.1
    have b := q.2.2.1
    intro i
    fin_cases i
    · exact B.vertex _ (a.1.trans a.2.1)
    · exact B.vertex _ a.2.1
    · exact B.vertex _ (b.1.trans b.2.1)
    · exact B.vertex _ b.2.1
  let v := ordered B.points p
  have val (i j k) : g {v i,v j} (v k) = f {v i,v j} (v k) :=
    eq _ (insert_subset_iff.mpr ⟨all _,singleton_subset_iff.mpr (all _)⟩) _ (all _)
  have same : data22 g v = data22 f v := by simp only [data22,ends,val]
  change exchange (data22 g v)
  rw [same]
  exact h t ht p hp q

theorem solve (w : Weight) : ∃ g : Weight, B.accepts g ∧
    (∀ E x, ¬ B.modified E x → g E x = w E x) ∧
    (∀ E x, x ∈ E → g E x = w E x) := by
  obtain ⟨g,u,e,h⟩ := transport B.solver B.place.inj w
  exact ⟨g,h,u,e⟩

end Patch

/-- Agreement is forced only inside a coarse cell. The cells may have
common boundary faces, edges and vertices. -/
def Separate {I : Type} (b : I → Patch) : Prop :=
  ∀ i j, i ≠ j → Disjoint (interior (b i).P) (b j).P

variable {I : Type} {b : I → Patch}

theorem Separate.outside (sep : Separate b) {i j} (ne : i ≠ j)
    {E x} (e : E ⊆ (b j).P) (a : x ∈ (b j).P) : ¬ (b i).modified E x := by
  intro h
  obtain ⟨y,hull,inside⟩ := (b i).penetrates h
  have both := convexHull_min (insert_subset_iff.mpr ⟨a,e⟩) (b j).cv hull
  exact disjoint_left.mp (sep i j ne) (interior_mono (b i).sub inside) both

/-- There is one physical weight function for all retained tetrahedra.
All edge endpoint weights are unchanged. So is the singleton on any
triangle that avoids every open residual region. -/
theorem common_exchange (sep : Separate b) (w : Weight) :
    ∃ g : Weight, (∀ i, (b i).accepts g) ∧ (∀ E x, x ∈ E → g E x = w E x) ∧
      ∀ E x, (∀ i, Disjoint (convexHull ℝ (insert x E)) (interior (b i).R)) →
        g E x = w E x := by
  classical
  choose f a off fixed using fun i => (b i).solve w
  let g : Weight := fun E x =>
    if h : ∃ i, (b i).modified E x then f h.choose E x else w E x
  refine ⟨g,fun i => (a i).congr ?_,?_,?_⟩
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
