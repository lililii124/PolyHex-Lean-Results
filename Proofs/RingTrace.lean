import ShownSides
import GateTriangles
import OpeningRemainder
import EndCaps

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical LocalScheme
open Projection (F H D)
open Pairing.Plan (inbound outbound ranks)

namespace LocalScheme.Patch
variable (B : Patch)

def Ring (e : H ≃ₗ[ℝ] H) (t : Fin 3 → X) :=
  ∀ j, B.FaceAt (F e.toLinearMap '' Aperture.ring t j)

theorem ring_of_skin {S : Set (Set X)} {e : H ≃ₗ[ℝ] H} {t : Fin 3 → X}
    (skin : B.C.HasSkin ((fun W => F e.toLinearMap '' W) '' S))
    (mem : ∀ j, Aperture.ring t j ∈ S) : B.Ring e t := by
  intro j
  obtain ⟨i,h⟩ := skin.2 _ ⟨_,mem j,rfl⟩
  exact ⟨i,h.1.2.2.2⟩

open TileCert TetPassage

theorem ringA {e : H ≃ₗ[ℝ] H} (h : Projection.PositiveOn e.toLinearMap (Tet v)) :
    (tunnelA e h).Ring e (entry false) ∧ (tunnelA e h).Ring e (exit false) := by
  have s := TA.geometric_skin.mapRest e h (finite_range _).isCompact_convexHull (subset false)
  exact ⟨ring_of_skin _ s (fun j => Or.inl (Or.inl (Or.inr (mem_range_self j)))),
    ring_of_skin _ s (fun j => Or.inl (Or.inr (mem_range_self j)))⟩

theorem ringB {e : H ≃ₗ[ℝ] H} (h : Projection.PositiveOn e.toLinearMap (Tet v)) :
    (tunnelB e h).Ring e (entry false) ∧ (tunnelB e h).Ring e (exit false) := by
  have s := TB.geometric_skin.mapRest e h (finite_range _).isCompact_convexHull (subset false)
  exact ⟨ring_of_skin _ s (fun j => Or.inl (Or.inl (Or.inr (mem_range_self j)))),
    ring_of_skin _ s (fun j => Or.inl (Or.inr (mem_range_self j)))⟩

theorem ringPA {e : H ≃ₗ[ℝ] H} (h : Projection.PositiveOn e.toLinearMap Turns.roof) :
    (turn e h).Ring e Turns.exitTri := by
  have s := PA.geometric_skin.mapRest e h Turns.roof_compact
    (iUnion_subset (Turns.band_sub false))
  exact ring_of_skin _ s (fun j => Or.inl (Or.inr (mem_range_self j)))

end LocalScheme.Patch

namespace Pairing
open TetPassage

noncomputable def tube (e : Chart) (h : Projection.PositiveOn e.toLinearMap (Tet v)) : SolidHex :=
  (TetPassage.block false).map e (by
    rw [block_body]
    exact fun _ hx => h (subset false hx))

theorem tube_body {e : Chart} (h : Projection.PositiveOn e.toLinearMap (Tet v)) :
    (tube e h).cell.body = F e.toLinearMap '' solid false := by
  rw [tube,SolidHex.map_body,block_body]

theorem tube_caps {e : Chart} (h : Projection.PositiveOn e.toLinearMap (Tet v)) :
    ((tube e h).face 4).body = F e.toLinearMap '' Aperture.cap (entry false) ∧
    ((tube e h).face 5).body = F e.toLinearMap '' Aperture.cap (exit false) := by
  constructor
  · rw [tube,SolidHex.map_face,block_entry]
  · rw [tube,SolidHex.map_face,block_exit]

theorem aperture_union {e : Chart} {t z : Fin 3 → X}
    (ind : AffineIndependent ℝ z) (send : ∀ i, F e.toLinearMap (t i) = z i)
    (pos : ∀ i, 0 < D e.toLinearMap (t i)) :
    (⋃ k, F e.toLinearMap '' Aperture.ring t k) =
      Tri z \ Assembly.relativeInterior (F e.toLinearMap '' Aperture.cap t) ∧
    F e.toLinearMap '' Aperture.cap t ⊆ Tri z := by
  classical
  let u := fun y => D e.toLinearMap (t (Function.invFun z y))
  have a (i) : D e.toLinearMap (t i) = u (z i) := by
    simp only [u,Function.leftInverse_invFun ind.injective i]
  let C : OpeningChart (Tri z) (z 0) u :=
    ⟨e,t,z,ind,rfl,rfl,send,a,fun j => (a j) ▸ pos j⟩
  exact ⟨C.ring_eq_remainder,C.cap_sub⟩

theorem tube_trim {e : Chart} (h : Projection.PositiveOn e.toLinearMap (Tet v))
    {t z : Fin 3 → X} (ind : AffineIndependent ℝ z)
    (send : ∀ i, F e.toLinearMap (t i) = z i) (pos : ∀ i, 0 < D e.toLinearMap (t i))
    {k : Fin 6} (face : ((tube e h).face k).body = F e.toLinearMap '' Aperture.cap t)
    (skin : Tri z ⊆ frontier (F e.toLinearMap '' Tet v)) :
    closure (interior (F e.toLinearMap '' Tet v) \ F e.toLinearMap '' solid false) ∩ Tri z ⊆
      ⋃ j, F e.toLinearMap '' Aperture.ring t j := by
  obtain ⟨eq,inc⟩ := aperture_union ind send pos
  rw [eq,← face]
  have sub : (tube e h).cell.body ⊆ F e.toLinearMap '' Tet v := by
    rw [tube_body];exact image_mono (subset false)
  have miss := (tube e h).terminal k (Projection.image_convex h (convex_convexHull ℝ _))
    sub (tube_body h).subset (face.subset.trans (inc.trans skin))
  exact fun _ hx => ⟨hx.2,fun bad => disjoint_left.mp miss bad hx.1⟩

theorem tube_traces {e : Chart} {x : Fin 4 → X} {w}
    (h : Frame.Realizes e.toLinearMap v x w) (rank : AffineIndependent ℝ x) :
    (Tri (inbound x) ⊆ frontier (F e.toLinearMap '' Tet v) →
      closure (interior (F e.toLinearMap '' Tet v) \ F e.toLinearMap '' solid false) ∩
        Tri (inbound x) ⊆ ⋃ j, F e.toLinearMap '' Aperture.ring (entry false) j) ∧
    (Tri (outbound x) ⊆ frontier (F e.toLinearMap '' Tet v) →
      closure (interior (F e.toLinearMap '' Tet v) \ F e.toLinearMap '' solid false) ∩
        Tri (outbound x) ⊆ ⋃ j, F e.toLinearMap '' Aperture.ring (exit false) j) := by
  have p (i) : 0 < D e.toLinearMap (v i) := (h.denominators i).symm ▸ h.weights i
  constructor
  · refine tube_trim h.positive (ranks rank).1 ?_ ?_ (tube_caps h.positive).1
    · intro i;fin_cases i
      · exact h.vertices 0
      · exact h.vertices 1
      · exact h.vertices 2
    · intro i;fin_cases i
      · exact p 0
      · exact p 1
      · exact p 2
  · refine tube_trim h.positive (ranks rank).2 ?_ ?_ (tube_caps h.positive).2
    · intro i;fin_cases i
      · exact h.vertices 0
      · exact h.vertices 1
      · exact h.vertices 3
    · intro i;fin_cases i
      · exact p 0
      · exact p 1
      · exact p 3

end Pairing
end PolyHex.Prescribed.Unnumbered
