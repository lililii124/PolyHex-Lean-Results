import GenericRay
import FaceTests

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {w : HexInput}

def time (a : Wall) (x v : Point) := gap a x / a.value v

def encounters (w : HexInput) (x v : Point) : Finset ℚ :=
  (Finset.univ.image fun i => time (wall w i) x v).filter
    fun t => 0 < t ∧ boundary w (x + t • v) = true

def inside (w : HexInput) (x : Point) : Bool :=
  boundary w x || (encounters w x (aim (wall w) x)).card % 2 == 1

theorem time_eq (a : Wall) (x v : Point) {t : ℝ} (nz : a.linear (cast v) ≠ 0)
    (h : a.linear (Ray.atTime (cast x) (cast v) t) = a.offset) :
    (time a x v : ℝ) = t := by
  rw [time,Rat.cast_div,cast_gap,← Wall.value_cast,div_eq_iff nz]
  rw [Ray.atTime,map_add,map_smul,smul_eq_mul] at h
  linarith

namespace Names
variable (N : Names Q w)

include N in
theorem all_nonzero (i) : (wall w i).linear ≠ 0 := by
  obtain ⟨j,rfl⟩ := N.index.surjective i
  exact N.planes.nz j

include N in
theorem skin (x) (hx : x ∈ frontier K) :
    ∃ i, (wall w i).linear x = (wall w i).offset := by
  obtain ⟨i,h⟩ := N.planes.on_frontier x hx
  exact ⟨N.index i,h⟩

include N in
theorem meets (x v : Point) (nz : ∀ i, (wall w i).linear (cast v) ≠ 0) (t : ℝ) :
    t ∈ (encounters w x v).image (fun r : ℚ => (r : ℝ)) ↔
    0 < t ∧ Ray.atTime (cast x) (cast v) t ∈ frontier K := by
  constructor
  · intro h
    obtain ⟨r,f,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,pos,e⟩ := Finset.mem_filter.mp f
    refine ⟨by exact_mod_cast pos,?_⟩
    simpa only [cast_add,cast_smul,Ray.atTime] using (N.frontier_test _).mp e
  · rintro ⟨p,h⟩
    obtain ⟨i,hit⟩ := N.skin _ h
    have eq := time_eq (wall w i) x v (nz i) hit
    refine Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨i,Finset.mem_univ _,rfl⟩,?_,?_⟩,eq⟩
    · have hr : (0:ℝ) < time (wall w i) x v := p.trans_eq eq.symm
      exact_mod_cast hr
    · rw [N.frontier_test,cast_add,cast_smul,eq]
      exact h

include N in
theorem inside_iff (d : Domain K) (x : Point) : inside w x = true ↔ cast x ∈ K := by
  rw [inside,Bool.or_eq_true,N.frontier_test,beq_iff_eq]
  by_cases m : cast x ∈ frontier K
  · exact iff_of_true (Or.inl m) (d.compact.isClosed.frontier_subset m)
  rw [or_iff_right m]
  let v := aim (wall w) x
  have g := general (wall w) x N.all_nonzero
  have crossing := Ray.crosses _ _ d N.skin g
  have a : Ray.atTime (cast x) (cast v) 0 = cast x := by
    rw [Ray.atTime,zero_smul,add_zero]
  have h := Ray.count d (Ray.continuous _ _) crossing
    (Ray.leaves d _ _ (starts _ _)) _ (r:=0) le_rfl (by rwa [a]) (N.meets x v g.1)
  rw [a,Finset.card_image_of_injective _ Rat.cast_injective] at h
  exact h.symm

end Names
end PolyHex.Prescribed.Unnumbered.RatGeom
