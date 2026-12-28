import BendBox

namespace PolyHex.Prescribed.Unnumbered.Bend
open Set Cubical BoundaryQuads
open CubeExample (cube)
noncomputable section

open Warp (w)
set_option maxHeartbeats 2600000

/-- Integer endpoints of the ten rectangles in twice the unit cube. -/
def lo : Fin 10 → Z :=
  ![![0,0,0],![2,0,0], ![0,0,0],![0,2,0],![0,0,2],![0,0,0],
    ![1,0,0],![1,2,0],![1,0,2],![1,0,0]]
def hi : Fin 10 → Z :=
  ![![0,2,2],![2,2,2], ![1,2,0],![1,2,2],![1,2,2],![1,0,2],
    ![2,2,0],![2,2,2],![2,2,2],![2,0,2]]
def src (u : RingVertex) : Z :=
  ![u.1.val, ![0,2,2,0] u.2, ![0,0,2,2] u.2]
def tile (f : Fin 10) := box (lo f) (hi f)
def raw (f : Fin 10) : Tuple := fun j => half (src (w f j))

theorem ordered : ∀ f i, lo f i ≤ hi f i := by decide
theorem halves : ∀ f, hi f 0 ≤ 1 ∨ 1 ≤ lo f 0 := by decide
theorem listed : ∀ f j, ∃ u : Corner, pick (lo f) (hi f) u = src (w f j) := by decide
theorem back : ∀ f u, ∃ j, src (w f j) = pick (lo f) (hi f) u := by decide

theorem tile_eq (f) : tile f = body (raw f) := by
  rw [tile,box_hull (ordered f)]
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨j,e⟩ := back f u
    exact ⟨j,congrArg half e⟩
  rintro ⟨j,rfl⟩
  obtain ⟨u,e⟩ := listed f j
  exact ⟨u,congrArg half e⟩

def bottom (k : Fin 2) : Z := ![k.val,0,0]
def top (k : Fin 2) : Z := ![(k.val:ℤ)+1,2,2]
def slab (k) := box (bottom k) (top k)
def parent : Fin 10 → Fin 2 := ![0,1,0,0,0,0,1,1,1,1]
def fixedAxis : Fin 10 → Fin 3 := ![0,0,2,1,2,1,2,1,2,1]
def upper : Fin 10 → Bool := ![false,true,false,true,true,false,false,true,true,false]
def bound (b : Bool) : ℤ := if b then 2 else 0

theorem slab_order : ∀ k i, bottom k i ≤ top k i := by decide
theorem slab_ends : ∀ k, top k 0 ≤ 1 ∨ 1 ≤ bottom k 0 := by decide
theorem selected : ∀ f i,
    (i = fixedAxis f → lo f i = bound (upper f) ∧ hi f i = bound (upper f)) ∧
    (i ≠ fixedAxis f → lo f i = bottom (parent f) i ∧ hi f i = top (parent f) i) := by decide
theorem containment : ∀ f i, bottom (parent f) i ≤ lo f i ∧ hi f i ≤ top (parent f) i := by decide

theorem val (b) : (bound b : ℝ)/2 = CubeExample.val b := by cases b <;> norm_num [bound,CubeExample.val]

theorem tile_test (x : X) (f) : x ∈ tile f ↔
    x ∈ slab (parent f) ∧ x (fixedAxis f) = CubeExample.val (upper f) := by
  constructor
  · intro h
    refine ⟨⟨(mono (fun i => (containment f i).1)).trans h.1,
      h.2.trans (mono (fun i => (containment f i).2))⟩,?_⟩
    obtain ⟨a,b⟩ := (selected f (fixedAxis f)).1 rfl
    have p := h.1 (fixedAxis f)
    have q := h.2 (fixedAxis f)
    simp only [half,a,b,val] at p q
    exact le_antisymm q p
  rintro ⟨h,e⟩
  have ok (i) : half (lo f) i ≤ x i ∧ x i ≤ half (hi f) i := by
    by_cases eq : i = fixedAxis f
    · obtain ⟨a,b⟩ := (selected f i).1 eq
      simp only [half,a,b,val]
      rw [eq,e]
      exact ⟨le_rfl,le_rfl⟩
    obtain ⟨a,b⟩ := (selected f i).2 eq
    simp only [half,a,b]
    exact ⟨h.1 i,h.2 i⟩
  exact ⟨fun i => (ok i).1,fun i => (ok i).2⟩

end
end PolyHex.Prescribed.Unnumbered.Bend
