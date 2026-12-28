import ShapeBounds
import WeightedHalfFill31
namespace PolyHex.Prescribed.Unnumbered.SJ.Tets
open Set Cubical LocalSplit StellarMap
variable {T U : Set FourNodes}

theorem union (a : Tets T) (b : Tets U) : Tets (T ∪ U) :=
  ⟨a.1.union b.1,fun x h => h.elim (a.2 x) (b.2 x)⟩

theorem expand {I : Type} [Finite I] (a : Tets T) (f : I → FourNodes → FourNodes)
    (c : ∀ i, Continuous (f i)) (h : ∀ i x, AffineIndependent ℝ x → AffineIndependent ℝ (f i x)) :
    ∃ U, Tets U ∧ ∀ i x, x ∈ T → f i x ∈ U := by
  refine ⟨⋃ i, f i '' T,⟨isCompact_iUnion (fun i => a.1.image (c i)),?_⟩,
    fun i x hx => mem_iUnion.mpr ⟨i,x,hx,rfl⟩⟩
  intro y hy
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
  exact h i _ (a.2 _ hx)

theorem permute (a : Tets T) :
    ∃ U, Tets U ∧ ∀ (e : Fin 4 ≃ Fin 4) x, x ∈ T → x ∘ e ∈ U :=
  a.expand (fun (e : Fin 4 ≃ Fin 4) x => x ∘ e)
    (fun e => continuous_pi (fun j => continuous_apply (e j)))
    (fun e _ h => h.comp_embedding e.toEmbedding)

theorem centroid (v : FourNodes) :
    evaluate v faceCoefficients =
      (1/3:ℝ) • v 0 + (1/3:ℝ) • v 1 + (1/3:ℝ) • v 2 := by
  rw [evaluate_apply,Fin.sum_univ_four]
  simp [faceCoefficients,add_assoc]

theorem zoom_center (z : Zoom) (v : FourNodes) :
    z.apply (evaluate v faceCoefficients) = evaluate (z.apply ∘ v) faceCoefficients := by
  rw [centroid,centroid]
  funext j
  simp only [Zoom.apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  ring

theorem zoom_child (z : Zoom) (v : FourNodes) (i) :
    z.apply ∘ three.tet v faceCoefficients i =
      three.tet (z.apply ∘ v) faceCoefficients i := by
  funext j
  simp only [Layout.tet,Function.comp_apply,replaced]
  split
  · exact zoom_center z v
  · rfl

theorem children (a : Tets T) :
    ∃ U, Tets U ∧ ∀ i v, v ∈ T → three.tet v faceCoefficients i ∈ U := by
  refine a.expand (fun i v => three.tet v faceCoefficients i) ?_
    (fun i _ h => three.independent h faceCoefficients_center.simplex i
      (pos faceCoefficients_center i))
  intro i
  apply continuous_pi
  intro j
  simp only [Layout.tet,Function.comp_apply,replaced,centroid]
  split_ifs <;> fun_prop

end PolyHex.Prescribed.Unnumbered.SJ.Tets
