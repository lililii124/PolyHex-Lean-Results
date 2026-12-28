import BeltValence
import WarpedExample

namespace PolyHex.Prescribed.Unnumbered.Warp
open Set Cubical BoundaryQuads PL.Neighborhood

theorem degree_four :
    ∃ p, ListedPoint skin p ∧ (adjacent skin p).ncard = 4 ∧
      (∃ a b c d, RingAt skin p a b c d) ∧ FacingPlanes skin p := by
  classical
  let p := v (1,0)
  have b : Bicuboid skin := ⟨v,list⟩
  have m (i) : quad i ∈ skin := (mem_skin _).mpr ⟨i,rfl⟩
  have t : ListedPoint skin p := ⟨_,m 2,3,rfl⟩
  let A : Finset RingVertex := {(1,1),(1,3),(0,0),(2,0)}
  have sub : (↑(A.image v) : Set X) ⊆ adjacent skin p := by
    intro x l
    obtain ⟨i,s,rfl⟩ := Finset.mem_image.mp l
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at s
    rcases s with rfl|rfl|rfl|rfl
    · exact ⟨_,m 2,2,by rw [pair_comm]; rfl⟩
    · exact ⟨_,m 5,2,rfl⟩
    · exact ⟨_,m 2,3,rfl⟩
    exact ⟨_,m 6,3,by rw [pair_comm]; rfl⟩
  have h := ncard_le_ncard sub (adjacent_finite _ _)
  rw [ncard_coe_Finset,Finset.card_image_of_injective _ inj,show A.card = 4 by decide] at h
  have e := le_antisymm (b.four t) h
  exact ⟨_,t,e,ring_at surface e,four_facing surface t e.le⟩

end PolyHex.Prescribed.Unnumbered.Warp
