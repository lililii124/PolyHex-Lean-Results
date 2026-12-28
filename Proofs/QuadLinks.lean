import Trivalent
import FacingIff

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p x y z : X} {v w : Tuple}

/-- An edge with these two endpoints in the given cyclic order or its reverse. -/
def Spoke (v : Tuple) (p x : X) := ∃ j, ({p,x} : Set X) = {v j,v (j+1)}

def Linked (B : Finset Tuple) (p x y : X) :=
  x ≠ y ∧ ∃ v ∈ B, Spoke v p x ∧ Spoke v p y

theorem Linked.swap (h : Linked B p x y) : Linked B p y x := by
  obtain ⟨n,v,b,i,j⟩ := h
  exact ⟨Ne.symm n,v,b,j,i⟩

theorem Linked.first (h : Linked B p x y) : x ∈ adjacent B p := by
  obtain ⟨_,v,b,i,_⟩ := h
  exact ⟨v,b,i⟩

theorem Spoke.location (h : Spoke v p x) :
    ∃ j, v j = p ∧ (v (j+1) = x ∨ v (j+3) = x) := by
  obtain ⟨i,e⟩ := h
  rcases Set.pair_eq_pair_iff.mp e with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨i,a.symm,Or.inl b.symm⟩
  exact ⟨i+1,a.symm,Or.inr (by rw [show i+1+3 = i by fin_cases i <;> rfl,b])⟩

theorem Spoke.ends (h : Spoke v p x) : p ∈ body v ∧ x ∈ body v := by
  obtain ⟨j,rfl,e⟩ := h.location
  refine ⟨subset_convexHull ℝ _ (mem_range_self _),subset_convexHull ℝ _ ?_⟩
  exact e.elim (fun m => ⟨_,m⟩) (fun m => ⟨_,m⟩)

theorem spoke_iff {g : Quad} (j : Fin 4) :
    Spoke g.v (g.v j) x ↔ g.v (j+1) = x ∨ g.v (j+3) = x := by
  constructor
  · intro u
    obtain ⟨i,h,a⟩ := u.location
    rwa [g.inj h] at a
  rintro (rfl|rfl)
  · exact ⟨j,rfl⟩
  exact ⟨j+3,by rw [show j+3+1 = j by fin_cases j <;> rfl,pair_comm]⟩

theorem spokes {g : Quad} (i : Spoke g.v p x) (j : Spoke g.v p y) (n : x ≠ y) :
    ∃ k, g.v k = p ∧ ({g.v (k+1),g.v (k+3)} : Set X) = {x,y} := by
  obtain ⟨k,rfl,h⟩ := i.location
  refine ⟨k,rfl,Set.pair_eq_pair_iff.mpr ?_⟩
  rcases h with a|a <;> rcases (spoke_iff k).mp j with b|b
  · exact (n (a.symm.trans b)).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨b,a⟩
  exact (n (a.symm.trans b)).elim

theorem spokes_unique (s : Surface K B) (b : v ∈ B) (c : w ∈ B)
    (u : Spoke v p x) (t : Spoke v p y) (n : x ≠ y)
    (f : x ∈ body w) (r : y ∈ body w) : v = w := by
  obtain ⟨g,rfl⟩ := (s.strict _ b).exists_quad
  obtain ⟨q,rfl⟩ := (s.strict _ c).exists_quad
  obtain ⟨i,_,e⟩ := spokes (g := g) u t n
  have l : ∀ j ∈ ({g.v (i+1),g.v (i+3)} : Set X), j ∈ q.body := by
    rw [e]
    rintro _ (rfl|h)
    · exact f
    rw [mem_singleton_iff.mp h]
    exact r
  by_contra ne
  have m := (contact_iff g (g.convex.inter q.convex)).mp (s.meet _ b _ c ne)
  obtain ⟨z,h,k⟩ := g.diagonals
  have d : z ∈ openSegment ℝ (g.v (i+1)) (g.v (i+3)) := by
    fin_cases i
    · exact k
    · rw [openSegment_symm]; exact h
    · rw [openSegment_symm]; exact k
    · exact h
  have o := q.convex.openSegment_subset (l _ (by simp)) (l _ (by simp)) d
  exact m.2 (g.center_forces m.1 (g.convex.inter q.convex)
    ⟨g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 h,o⟩ h k)

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
