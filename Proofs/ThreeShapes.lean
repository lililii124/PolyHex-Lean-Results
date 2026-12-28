import ExchangeShapes
import CompactQuality

namespace PolyHex.Prescribed.Unnumbered.SJ
open Cubical Set LocalSplit RealWeights TileRule
variable {W : Set ℝ} {T : Set FourNodes}

theorem three_shapes (ht : Tets T) (hw : Scalars W) :
    ∃ S, Shapes S ∧ ∀ (z : Zoom) (v : FourNodes), AffineIndependent ℝ v →
      z.apply ∘ v ∈ T → ∀ w, Capped W w →
        ∃ L : HexFilling (LocalSplit.hull v) (Fin 258),
          Skin31 L v faceCoefficients (data31 w v) ∧ Within S z L := by
  obtain ⟨U,hu,sub⟩ := ht.children
  obtain ⟨V,hv,small⟩ := allocated hw
  obtain ⟨S,c,eq⟩ := exchange_shapes hu hv
  refine ⟨S,c,fun z v i m w hw => ?_⟩
  let p := data31 w v
  have one (j) : z.apply ∘ three.tet v faceCoefficients j ∈ U := by
    rw [Tets.zoom_child]
    exact sub j _ m
  have a := faceCoefficients_center
  choose L skin good using fun j => eq z _
    (three.independent i a.simplex j (pos a j)) (one j)
    (allocation p j) (small w hw v j) (child_exchange p j)
  let e := (Finite.equivFinOfCardEq
    (join31_card (J:=fun _ => Fin 86) (n:=86) (fun _ => by simp))).symm
  let M := join31 i a L skin
  have bound : Within S z M := fun u => good u.1 u.2
  exact ⟨M.reindex e,(join31_skin i a L skin).mono (fun R => (M.reindex_facet e R).mpr),
    bound.renumber e⟩

def Refinements (T : Set FourNodes) (W : Set ℝ) (S : Set Nodes) : Prop :=
  ∀ (z : Zoom) (v : FourNodes), AffineIndependent ℝ v →
    z.apply ∘ v ∈ T → ∀ w, Capped W w →
    (exchange (data22 w v) → ∃ L : HexFilling (LocalSplit.hull v) (Fin 86),
      Prescribes L v (data22 w v) ∧ Within S z L) ∧
    ∃ L : HexFilling (LocalSplit.hull v) (Fin 258),
      Skin31 L v faceCoefficients (data31 w v) ∧ Within S z L

theorem refinements (ht : Tets T) (hw : Scalars W) :
    ∃ S, Shapes S ∧ Refinements T W S := by
  obtain ⟨A,a,two⟩ := exchange_shapes ht hw
  obtain ⟨B,b,three⟩ := three_shapes ht hw
  refine ⟨_,a.union b,fun z v i m w h => ⟨fun e => ?_,?_⟩⟩
  · obtain ⟨L,skin,good⟩ := two z v i m _ (h.two v) e
    exact ⟨L,skin,good.mono subset_union_left⟩
  · obtain ⟨L,skin,good⟩ := three z v i m w h
    exact ⟨L,skin,good.mono subset_union_right⟩

end PolyHex.Prescribed.Unnumbered.SJ
