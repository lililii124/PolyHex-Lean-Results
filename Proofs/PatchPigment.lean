import RingTrace

namespace PolyHex.Prescribed.Unnumbered.LocalScheme.Patch
open Set Cubical
open Projection (F H)
noncomputable section
variable (B : Patch)

def Node (x : X) := ∃ i < B.n, B.points i = x

def tone (x : X) : Bool := by
  classical
  exact if h : B.Node x then B.c h.choose == 1 else false

theorem tone_at (i : ℕ) (hi : i < B.n) : B.tone (B.points i) = (B.c i == 1) := by
  have h : B.Node (B.points i) := ⟨i,hi,rfl⟩
  have e : h.choose = i := B.place.inj h.choose_spec.1 hi h.choose_spec.2
  simp only [tone,dif_pos h,e]

variable {B} {x : X}

theorem Node.member (h : B.Node x) : x ∈ B.R := by
  obtain ⟨i,hi,rfl⟩ := h
  exact B.place.within B.all hi

theorem Node.appears (h : B.Node x) : ∃ j, x ∈ range (B.C.v j) := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨t,mt,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp B.all i (List.mem_range.mpr hi))
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mt
  obtain ⟨k,e⟩ := row_mem (t := B.ts.get j) (x := i) (by simpa using hit)
  refine ⟨j,?_⟩
  rw [B.place.atRow]
  exact ⟨k,congrArg B.points e⟩

theorem Node.on_face (h : B.Node x) {W} (face : B.FaceAt W) (hx : x ∈ W) :
    IsExtreme ℝ W {x} := by
  obtain ⟨i,hi⟩ := h.appears
  obtain ⟨j,hj⟩ := face
  have m := B.C.vertex_transfer hi (hj.1 hx)
  have ext := PyramidFaces.subset_extreme (B.C.rank j) (singleton_subset_iff.mpr m)
  rw [convexHull_singleton] at ext
  exact ext.mono hj.1 (singleton_subset_iff.mpr hx)

theorem Node.on_ring (h : B.Node x) {e : H ≃ₗ[ℝ] H} {t : Fin 3 → X}
    (a : B.Ring e t) (pos : Projection.PositiveOn e.toLinearMap (Tri t))
    (hx : x ∈ ⋃ j, F e.toLinearMap '' Aperture.ring t j) :
    (∃ j, F e.toLinearMap (t j) = x) ∨
      ∃ j, F e.toLinearMap (Aperture.corner t j) = x := by
  obtain ⟨j,m⟩ := mem_iUnion.mp hx
  have pt := isExtreme_singleton.mp (h.on_face (a j) m)
  have hp : Projection.PositiveOn e.toLinearMap (range (Aperture.ringPoints t j)) :=
    fun _ hz => pos (Aperture.ring_sub t j (subset_convexHull ℝ _ hz))
  rw [Aperture.ring,Projection.image_convexHull hp] at pt
  obtain ⟨_,⟨l,rfl⟩,hh⟩ := extremePoints_convexHull_subset pt
  unfold Aperture.ringPoints Aperture.triples at hh
  cases hz : Aperture.table j l with
  | inl i => rw [hz] at hh; exact Or.inl ⟨i,hh⟩
  | inr i => rw [hz] at hh; exact Or.inr ⟨i,hh⟩

def Original (B : Patch) (c : X → Bool) :=
  ∀ y, IsExtreme ℝ B.P {y} → B.tone y = c y

theorem original {n} {q : Fin n → X} {c : X → Bool}
    (p : B.P = convexHull ℝ (range q)) (h : ∀ i, B.tone (q i) = c (q i)) :
    B.Original c := by
  intro y ex
  rw [p] at ex
  obtain ⟨i,rfl⟩ := extremePoints_convexHull_subset (isExtreme_singleton.mp ex)
  exact h i

def striped (j : Fin 4) := decide (j.val % 2 = 1)

def Stripes (B : Patch) (e : H ≃ₗ[ℝ] H) (t : Fin 3 → X) :=
  ∀ j, B.tone (F e.toLinearMap (Aperture.corner t j)) = striped j

theorem Stripes.agree {A : Patch} {e f : H ≃ₗ[ℝ] H} {t u : Fin 3 → X}
    (a : A.Stripes e t) (b : B.Stripes f u)
    (s : Aperture.Aligned e.toLinearMap f.toLinearMap t (Aperture.swap u))
    (hc : ∃ j, F e.toLinearMap (Aperture.corner t j) = x) : A.tone x = B.tone x := by
  obtain ⟨j,rfl⟩ := hc
  rw [a,s.corners_swap,b]
  exact (by decide : ∀ i, striped i = striped (-i)) j

end
end PolyHex.Prescribed.Unnumbered.LocalScheme.Patch
