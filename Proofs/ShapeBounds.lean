import ShapeControl
import MirrorTetStandard

namespace PolyHex.Prescribed.Unnumbered.SJ
open Set Cubical
abbrev FourNodes := Fin 4 → X
def Tets (T : Set FourNodes) := IsCompact T ∧ ∀ v ∈ T, AffineIndependent ℝ v
def Scalars (W : Set ℝ) := IsCompact W ∧ ∀ a ∈ W, 0 < a

def Within (S : Set Nodes) (z : Zoom) {K : Set X} {I : Type} (L : HexFilling K I) :=
  ∀ i, z.nodes (L.block i).cell.corner ∈ S

theorem Within.mono {S T : Set Nodes} {z : Zoom} {K : Set X} {I : Type}
    {L : HexFilling K I} (h : Within S z L) (sub : S ⊆ T) : Within T z L :=
  fun i => sub (h i)

theorem Within.renumber {S : Set Nodes} {z : Zoom} {K : Set X} {I J : Type}
    {L : HexFilling K I} (h : Within S z L) (e : J ≃ I) : Within S z (L.reindex e) :=
  fun i => h (e i)

theorem gather {A : Type} [TopologicalSpace A] [CompactSpace A] {J : Type} [Finite J]
    (f : A → J → HexCell) (c : ∀ i u, Continuous (fun a => (f a i).corner u)) :
    ∃ S, Shapes S ∧ ∀ a i, (f a i).corner ∈ S := by
  refine ⟨⋃ i, range (fun a => (f a i).corner),⟨?_,?_⟩,fun a i =>
    mem_iUnion.mpr ⟨i,mem_range_self a⟩⟩
  · exact isCompact_iUnion (fun i => isCompact_range (continuous_pi (c i)))
  · intro p hp
    obtain ⟨i,a,rfl⟩ := mem_iUnion.mp hp
    exact ⟨f a i,rfl⟩

namespace Scalars
variable {W V : Set ℝ}

theorem one : Scalars ({1} : Set ℝ) :=
  ⟨isCompact_singleton,fun _ h => (mem_singleton_iff.mp h).symm ▸ one_pos⟩

theorem union (a : Scalars W) (b : Scalars V) : Scalars (W ∪ V) :=
  ⟨a.1.union b.1,fun x hx => hx.elim (a.2 x) (b.2 x)⟩

theorem ratios (a : Scalars W) (b : Scalars V) :
    ∃ D, Scalars D ∧ ∀ x ∈ W, ∀ y ∈ V, x / y ∈ D := by
  let f : ℝ × ℝ → ℝ := fun p => p.1 / p.2
  have hc : ContinuousOn f (W ×ˢ V) :=
    continuous_fst.continuousOn.div continuous_snd.continuousOn
      (fun p h => (b.2 _ h.2).ne')
  refine ⟨f '' (W ×ˢ V),⟨(a.1.prod b.1).image_of_continuousOn hc,?_⟩,
    fun x hx y hy => ⟨(x,y),⟨hx,hy⟩,rfl⟩⟩
  rintro _ ⟨p,h,rfl⟩
  exact div_pos (a.2 _ h.1) (b.2 _ h.2)

theorem products (a : Scalars W) (b : Scalars V) :
    ∃ D, Scalars D ∧ ∀ x ∈ W, ∀ y ∈ V, x * y ∈ D := by
  refine ⟨(fun p : ℝ × ℝ => p.1 * p.2) '' (W ×ˢ V),
    ⟨(a.1.prod b.1).image (continuous_fst.mul continuous_snd),?_⟩,
    fun x hx y hy => ⟨(x,y),⟨hx,hy⟩,rfl⟩⟩
  rintro _ ⟨p,h,rfl⟩
  exact mul_pos (a.2 _ h.1) (b.2 _ h.2)
end Scalars

end PolyHex.Prescribed.Unnumbered.SJ
