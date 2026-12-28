import DetourPlacement

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}
variable (p : Plan Q) (i : Fin (F/2))

/-- Parameterize the two untraversed cells with the singleton color last. -/
def plain (b : Bool) : Fin 4 → X :=
  ![p.mid i,p.f.z,p.v i true 2,p.v i true (if b then 3 else 1)]

def plainSide (b : Bool) : Fin 4 := if b then 2 else 1

theorem last_two (b) :
    let t := p.smallTet i (plainSide b)
    (t 2 = p.plain i b 2 ∧ t 3 = p.plain i b 3) ∨
    (t 2 = p.plain i b 3 ∧ t 3 = p.plain i b 2) := by
  cases b
  · rcases p.pair_slots i 1 with a|a
    · exact Or.inr a
    · exact Or.inl a.symm
  · rcases p.pair_slots i 2 with a|a
    · exact Or.inl a
    · exact Or.inr a.symm

theorem plain_place (b) :
    AffineIndependent ℝ (p.plain i b) ∧
    Tet (p.plain i b) = p.piece i (some (some (plainSide b))) := by
  let t := p.smallTet i (plainSide b)
  have h := p.nondegenerate i (plainSide b)
  change AffineIndependent ℝ t ∧ Tet t = _ at h
  rcases p.last_two i b with h'|h'
  · have eq : p.plain i b = t := by
      funext j; fin_cases j
      · rfl
      · rfl
      · exact h'.1.symm
      · exact h'.2.symm
    rw [eq]; exact h
  · let e := Equiv.swap (2 : Fin 4) 3
    have eq : p.plain i b = t ∘ e := by
      funext j; fin_cases j
      · rfl
      · rfl
      · exact h'.2.symm
      · exact h'.1.symm
    rw [eq,← h.2]
    refine ⟨h.1.comp_embedding e.toEmbedding,?_⟩
    rw [Tet,range_comp,e.surjective.range_eq,image_univ]
    rfl

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
