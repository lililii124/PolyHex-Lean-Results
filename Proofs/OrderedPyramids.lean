import DetourFrames

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical

def orderedBase (g : Quad) (r : Reading) (z : X) : Fin 5 → X :=
  ![g.v (readAt r 0),g.v (readAt r 1),g.v (readAt r 2),g.v (readAt r 3),z]

theorem ordered_cross (g : Quad) (r : Reading) (z : X) :
    crossing (orderedBase g r z) := by
  obtain ⟨p,a,b⟩ := g.diagonals
  have c : p ∈ openSegment ℝ (g.v 2) (g.v 0) := by rw [openSegment_symm]; exact a
  have d : p ∈ openSegment ℝ (g.v 3) (g.v 1) := by rw [openSegment_symm]; exact b
  refine ⟨p,?_⟩
  rcases r with ⟨j,u⟩
  cases u <;> fin_cases j <;> constructor <;> first | exact a | exact b | exact c | exact d

theorem ordered_body (g : Quad) (r : Reading) (z : X) :
    convexHull ℝ (range (orderedBase g r z)) = peak z g.body := by
  have eq : range (orderedBase g r z) = insert z (range g.v) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inr (mem_range_self (readAt r 0))
      · exact Or.inr (mem_range_self (readAt r 1))
      · exact Or.inr (mem_range_self (readAt r 2))
      · exact Or.inr (mem_range_self (readAt r 3))
      · exact Or.inl rfl
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨4,rfl⟩
      obtain ⟨j,rfl⟩ := (by decide : ∀ r i, ∃ j, readAt r j = i) r i
      exact ⟨j.castSucc,by fin_cases j <;> rfl⟩
  rw [eq,peak,Quad.body,PyramidFaces.insert_hull]

theorem ordered_independent (g : Quad) (r : Reading) {z : X} {S : Set X}
    (cl : IsClosed S) (hz : z ∈ S) (vis : Cone.Visible S z) (sub : g.body ⊆ frontier S) :
    AffineIndependent ℝ (Frame.framePart (orderedBase g r z)) := by
  have ne : ∀ r : Reading, readAt r 0 ≠ readAt r 1 ∧ readAt r 0 ≠ readAt r 2 ∧
      readAt r 1 ≠ readAt r 2 := by decide
  let t : Fin 3 → X := ![g.v (readAt r 0),g.v (readAt r 1),g.v (readAt r 2)]
  have hi : AffineIndependent ℝ t :=
    g.three _ _ _ (ne r).1 (ne r).2.2 (ne r).2.1.symm
  have ht : range t ⊆ range g.v := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact mem_range_self (readAt r 0)
    · exact mem_range_self (readAt r 1)
    · exact mem_range_self (readAt r 2)
  have h := ConeSimplex.affine_cons cl hz vis hi ((convexHull_mono ht).trans sub)
  let e : Fin 4 ↪ Fin 4 := ⟨fun i => i+1,fun _ _ eq => add_right_cancel eq⟩
  have eq : Frame.framePart (orderedBase g r z) =
      Fin.cons (α := fun _ : Fin 4 => X) z t ∘ e := by funext i; fin_cases i <;> rfl
  rw [eq]
  exact h.comp_embedding e

namespace Plan
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}
variable (p : Plan Q) (i : Fin (F/2))

def leftBase := orderedBase (Q.quad (p.index i false)) (p.order.reading (i,false)) p.f.z

def reverse (r : Reading) : Reading := (r.1,!r.2)

def rightBase := orderedBase (Q.quad (p.index i true)) (reverse (p.order.reading (i,true))) (p.mid i)

theorem pyramid_targets (d : Domain K) :
    AffineIndependent ℝ (Frame.framePart (p.leftBase i)) ∧
    AffineIndependent ℝ (Frame.framePart (p.rightBase i)) ∧
    convexHull ℝ (range (p.leftBase i)) = p.piece i none ∧
    convexHull ℝ (range (p.rightBase i)) = p.piece i (some none) := by
  refine ⟨ordered_independent _ _ d.compact.isClosed p.f.inside p.f.visible ?_,
    ordered_independent _ _ (p.f.compact _).isClosed (interior_subset (p.inner i))
      (p.f.visible_inside _ (p.inner i)) ?_,ordered_body _ _ _,ordered_body _ _ _⟩
  · exact fun x hx => (Q.skin x).mpr ⟨_,hx⟩
  · rw [← p.f.skin]
    exact subset_iUnion (p.f.tile _) none

theorem reverse_zero : ∀ r, readAt (reverse r) 0 = readAt r 0 := by decide
theorem reverse_one : ∀ r, readAt (reverse r) 1 = readAt r 3 := by decide

theorem marked : p.leftBase i 0 = p.rightBase i 0 := by
  change p.v i false 0 = (Q.quad _).v (readAt (reverse _) 0)
  rw [reverse_zero]
  exact p.order.fixed i 0 (by decide)

end Plan
end PolyHex.Prescribed.Unnumbered.Pairing
