import ShapeBounds
import TerminalQuality

namespace PolyHex.Prescribed.Unnumbered.SJ
open Set Cubical MirrorTet

theorem terminal_shapes {T : Set FourNodes} {W V : Set ℝ}
    (ht : Tets T) (hw : Scalars W) (hv : Scalars V) :
    ∃ S, Shapes S ∧ ∀ (z : Zoom) (p : FourNodes) (hp : AffineIndependent ℝ p),
      z.apply ∘ p ∈ T → ∀ (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i)
      (w : Fin 4 → ℝ) (h : ∀ i, 0 < w i),
      (∀ i, s i ∈ V) → (∀ i, w i ∈ W) → Within S z (realize hs p hp w h) := by
  letI : CompactSpace ↥T := isCompact_iff_compactSpace.mp ht.1
  letI : CompactSpace ↥W := isCompact_iff_compactSpace.mp hw.1
  letI : CompactSpace ↥V := isCompact_iff_compactSpace.mp hv.1
  let A := ↥T × (Fin 3 → ↥V) × (Fin 4 → ↥W)
  let t (a : A) : FourNodes := a.1.val
  let f (a : A) (i : Fin 3) := (a.2.1 i).val
  let g (a : A) (i : Fin 4) := (a.2.2 i).val
  have it (a : A) : AffineIndependent ℝ (t a) := ht.2 _ a.1.property
  have pf (a : A) (i) : 0 < f a i := hv.2 _ (a.2.1 i).property
  have pg (a : A) (i) : 0 < g a i := hw.2 _ (a.2.2 i).property
  have ct (i) : Continuous (fun a => t a i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have cf (i) : Continuous (fun a => f a i) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd.fst)
  have cg (i) : Continuous (fun a => g a i) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd.snd)
  obtain ⟨S,c,inS⟩ := gather (fun a i =>
    ((realize (pf a) (t a) (it a) (g a) (pg a)).block i).cell)
    (Parametric.transported it pf pg ct cf cg)
  refine ⟨S,c,fun z p hp zh s hs w h vs ww i => ?_⟩
  rw [Parametric.zoomed hp hs h z (ht.2 _ zh)]
  exact inS (⟨_,zh⟩,fun j => ⟨_,vs j⟩,fun j => ⟨_,ww j⟩) i

end PolyHex.Prescribed.Unnumbered.SJ
