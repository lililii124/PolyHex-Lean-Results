import ValenceFour
import SevenGeneral
import EmbeddedMesh

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads PL.Neighborhood
variable {B : Finset Tuple} {p : X}

def ring_step (u : RingVertex) : Fin 4 → RingVertex :=
  ![(u.1,u.2+1),(u.1,u.2+3),(u.1+1,u.2),(u.1+2,u.2)]

theorem panel_steps (f : Panel) (r : Reading) (j : Fin 4) :
    let a := panelVertex f (readAt r j)
    let b := panelVertex f (readAt r (j+1))
    (∃ k, ring_step a k = b) ∧ ∃ k, ring_step b k = a := by
  have walk : ∀ f : Panel, ∀ i : Fin 4,
      (∃ k, ring_step (panelVertex f i) k = panelVertex f (i+1)) ∧
      ∃ k, ring_step (panelVertex f (i+1)) k = panelVertex f i := by decide
  have order : ∀ r : Reading, ∀ j,
      readAt r (j+1) = readAt r j + 1 ∨ readAt r j = readAt r (j+1) + 1 := by decide
  dsimp only
  rcases order r j with a|a
  · rw [a]
    exact walk _ _
  rw [a]
  exact (walk _ _).symm

theorem Bicuboid.four (h : Bicuboid B) (hp : ListedPoint B p) :
    (adjacent B p).ncard ≤ 4 := by
  classical
  obtain ⟨v,i,r,m⟩ := h
  obtain ⟨f,l,j,rfl⟩ := hp
  obtain ⟨t,rfl⟩ := (m _).mp l
  let a := panelVertex t (readAt (r t) j)
  let U : Finset X := Finset.univ.image (v ∘ ring_step a)
  have sub : adjacent B (v a) ⊆ (↑U : Set X) := by
    rintro x ⟨g,k,u,e⟩
    obtain ⟨q,rfl⟩ := (m _).mp k
    obtain ⟨b,c⟩ := panel_steps q (r q) u
    unfold panelTuple at e
    rcases Set.pair_eq_pair_iff.mp e with ⟨d,w⟩|⟨d,w⟩
    · obtain ⟨z,y⟩ := b
      exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,by
        change v (ring_step a z) = x
        rw [i d,y,← w]⟩
    obtain ⟨z,y⟩ := c
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,by
      change v (ring_step a z) = x
      rw [i d,y,← w]⟩
  have k := ncard_le_ncard sub U.finite_toSet
  rw [ncard_coe_Finset] at k
  exact k.trans (Finset.card_image_le.trans (by simp))

theorem PL.Sphere.bicuboid (s : PL.Sphere B) (h : Bicuboid B) :
    Domain (PL.enclosed B) ∧ Surface (PL.enclosed B) B ∧
      ∃ C, Mesh (PL.enclosed B) B C ∧
        C.card ≤ (385568 * (16385 * 4096)) * 10^3 ∧
        (RationalSurface B → RationalMesh C) ∧
        (WarpedBicuboid B → 7 ≤ C.card) := by
  obtain ⟨d,t⟩ := four_domain s (fun _ hp => h.four hp)
  have b := bicuboid_card h
  obtain ⟨C,m,q,k⟩ := s.enclosed_mesh (by rw [b])
  rw [b] at q
  exact ⟨d,t,C,m,q,k,fun w => warped_seven_general d t w m⟩

end PolyHex.Prescribed.Unnumbered
