import BendLocal
import OneReflex

namespace PolyHex.Prescribed.Unnumbered.Bend
open Set Cubical BoundaryQuads
open CubeExample (cube)
noncomputable section

open Warp (w)
open Unbent

def ridge : Set X := {v (1,2),v (1,3)}

theorem mids : ∀ f j, let u := w f j; let t := w f (j+1)
    pt u 0 + pt t 0 ≠ 2 ∨ pt u 2 + pt t 2 < 4 ∨
    (u = (1,2) ∧ t = (1,3)) ∨ (u = (1,3) ∧ t = (1,2)) := by decide

theorem unique {A} (h : Edge panels A) (r : Reflex solid A) : A = ridge := by
  obtain ⟨t,m,j,rfl⟩ := h
  obtain ⟨f,rfl⟩ := (listed_panel _).mp m
  have bad : ¬ Local solid ((1/2:ℝ) • (quad f j+quad f (j+1))) := by
    intro k
    refine locally_convex_not_reflex _ ?_ r
    intro x y _ g
    rcases Set.pair_eq_pair_iff.mp g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact k
    rw [add_comm]
    exact k
  rcases mids f j with d|d|⟨a,b⟩|⟨a,b⟩
  · exfalso
    apply bad
    apply near
    left
    simp only [quad,Pi.smul_apply,smul_eq_mul,Pi.add_apply,at_v]
    have a : (pt (w f j) 0 : ℝ)+pt (w f (j+1)) 0 ≠ 2 := by exact_mod_cast d
    intro g
    exact a (by linarith)
  · exfalso
    apply bad
    apply near
    right
    simp only [quad,Pi.smul_apply,smul_eq_mul,Pi.add_apply,at_v]
    have a : (pt (w f j) 2 : ℝ)+pt (w f (j+1)) 2 < 4 := by exact_mod_cast d
    linarith
  · rw [quad,quad,a,b]
    rfl
  rw [quad,quad,a,b,Set.pair_comm]
  rfl

theorem count : reflexCount solid panels = 1 := by
  classical
  have n : reflexCount solid panels ≠ 0 :=
    fun h => nonconvex ((reflex_zero_iff_convex domain surface).mp h)
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.mpr n)
  unfold reflexCount
  apply Finset.card_le_one.mpr
  intro A a B b
  obtain ⟨u,r⟩ := Finset.mem_filter.mp a
  obtain ⟨v,s⟩ := Finset.mem_filter.mp b
  exact (unique ((raw_edges_iff _ _).mp u) r).trans (unique ((raw_edges_iff _ _).mp v) s).symm

theorem realized :
    ∃ K B, Domain K ∧ Surface K B ∧ PL.Ball K ∧ PL.Sphere B ∧ PL.Extension B ∧
      RationalSurface B ∧ Bicuboid B ∧ B.card = 10 ∧ ¬ Convex ℝ K ∧ reflexCount K B = 1 ∧
      (∀ δ, ∃ T, Triangulation K B δ T ∧ T.card = 20) ∧
      ∃ C, Mesh K B C ∧ C.card = 161080 := by
  refine ⟨solid,panels,domain,surface,ball,sphere,extension,rat,⟨v,list⟩,card,nonconvex,count,?_,?_⟩
  · intro δ
    have h := one_reflex_tets domain surface count.le δ
    rw [card] at h
    exact h
  have h := one_reflex_hex domain surface count.le (by rw [card])
  rw [card] at h
  exact h

end
end PolyHex.Prescribed.Unnumbered.Bend
