import ZonoSkin
import RegionContact

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
open Set Cubical BoundaryQuads
noncomputable section
open scoped Classical
variable {n : ℕ} (D : Data n) {x : X} {w : Params n} {B : Finset Tuple}

def floorPlane (w : Params n) (f : Triple n) := D.level w (D.plane w f)

theorem belongs (g : D.generic w) (f : Triple n) :
    x ∈ D.region w f ↔ x ∈ D.solid ∧ D.Best w x f := by
  refine ⟨fun k => ⟨D.sub w f k,?_⟩,fun k => D.best_mem g k.1 k.2⟩
  obtain ⟨t,b,rfl,r⟩ := D.region_witness k
  exact fun u => (D.level_le (D.plane w u) w t b).trans_eq r

theorem meet (g : D.generic w) (f q : Triple n) :
    IsExtreme ℝ (D.region w f) (D.region w f ∩ D.region w q) := by
  have eq : D.region w f ∩ D.region w q =
      equalizer (D.region w f) (D.floorPlane w q) (D.floorPlane w f) := by
    ext y
    constructor
    · exact fun h => ⟨h.1,le_antisymm (((D.belongs g f).mp h.1).2 q)
        (((D.belongs g q).mp h.2).2 f)⟩
    · intro h
      obtain ⟨a,k⟩ := (D.belongs g f).mp h.1
      exact ⟨h.1,(D.belongs g q).mpr ⟨a,fun i => (k i).trans_eq h.2.symm⟩⟩
  rw [eq]
  exact (View.Sight.tie (D.level_aff _ _) (D.level_aff _ _)
    (prism (D.base w f) (D.axes f)).2.1 (fun _ h => ((D.belongs g f).mp h).2 q)).2

def cells (w : Params n) : Finset (Set X) := Finset.univ.image (D.region w)

theorem listed (A : Set X) : A ∈ D.cells w ↔ ∃ f, D.region w f = A := by
  simp [cells]

theorem mesh (a : Admissible D.solid B) (g : D.generic w) :
    Mesh D.solid B (D.cells w) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro A b
    obtain ⟨f,rfl⟩ := (D.listed _).mp b
    exact (prism (D.base w f) (D.axes f)).1
  · intro A b
    obtain ⟨f,rfl⟩ := (D.listed _).mp b
    exact (prism (D.base w f) (D.axes f)).2.1
  · intro A b
    obtain ⟨f,rfl⟩ := (D.listed _).mp b
    exact (prism (D.base w f) (D.axes f)).2.2
  · intro y
    constructor
    · intro m
      obtain ⟨f,k⟩ := D.best_exists w y
      exact ⟨_,(D.listed _).mpr ⟨f,rfl⟩,D.best_mem g m k⟩
    rintro ⟨A,b,m⟩
    obtain ⟨f,rfl⟩ := (D.listed _).mp b
    exact D.sub w f m
  · intro A b C c
    obtain ⟨f,rfl⟩ := (D.listed _).mp b
    obtain ⟨q,rfl⟩ := (D.listed _).mp c
    exact D.meet g f q
  intro S
  constructor
  · rintro ⟨⟨A,b,d⟩,u⟩
    obtain ⟨f,rfl⟩ := (D.listed _).mp b
    exact D.outer_panel a g d u
  rintro ⟨v,b,rfl⟩
  obtain ⟨f,k⟩ := D.inner_panel a g b
  exact ⟨⟨_,(D.listed _).mpr ⟨f,rfl⟩,k⟩,fun y m => (a.2.1.skin y).mpr ⟨_,b,m⟩⟩

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
