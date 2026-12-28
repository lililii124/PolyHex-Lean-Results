import BandRoute

namespace PolyHex.Prescribed.Unnumbered.Pairing
open Set Cubical
open Projection (F D)
open Plan (inbound outbound ranks)
open TetPassage (entry exit)

theorem aperture_relative {e : Chart} {t z : Fin 3 → X}
    (ind : AffineIndependent ℝ z) (send : ∀ i, F e.toLinearMap (t i) = z i)
    (pos : ∀ i, 0 < D e.toLinearMap (t i)) :
    F e.toLinearMap '' Aperture.cap t ⊆ Assembly.relativeInterior (Tri z) := by
  classical
  let u := fun y => D e.toLinearMap (t (Function.invFun z y))
  have a (i) : D e.toLinearMap (t i) = u (z i) := by
    simp only [u,Function.leftInverse_invFun ind.injective i]
  let C : OpeningChart (Tri z) (z 0) u :=
    ⟨e,t,z,ind,rfl,rfl,send,a,fun j => (a j) ▸ pos j⟩
  exact C.cap_relative

theorem tube_windows {e : Chart} {x : Fin 4 → X} {w}
    (h : Frame.Realizes e.toLinearMap TetPassage.v x w) (rank : AffineIndependent ℝ x) :
    (straight e h.positive).cap false ⊆ Assembly.relativeInterior (Tri (inbound x)) ∧
    (straight e h.positive).cap true ⊆ Assembly.relativeInterior (Tri (outbound x)) := by
  rw [(straight_caps h.positive).1,(straight_caps h.positive).2]
  have p (i) : 0 < D e.toLinearMap (TetPassage.v i) := (h.denominators i).symm ▸ h.weights i
  constructor
  · refine aperture_relative (ranks rank).1 ?_ ?_
    · intro i;fin_cases i
      · exact h.vertices 0
      · exact h.vertices 1
      · exact h.vertices 2
    · intro i;fin_cases i
      · exact p 0
      · exact p 1
      · exact p 2
  · refine aperture_relative (ranks rank).2 ?_ ?_
    · intro i;fin_cases i
      · exact h.vertices 0
      · exact h.vertices 1
      · exact h.vertices 3
    · intro i;fin_cases i
      · exact p 0
      · exact p 1
      · exact p 3

namespace Plan
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q} (D : p.Charts)

/-- A matched opening, including the two-sided isolation of its closed cap. -/
def Connection (a : BandId F) (b : Bool) (c : BandId F) (s : Bool) : Prop :=
  (line D a).cap b = (line D c).cap s ∧ home a ≠ home c ∧
    ∀ x ∈ (line D a).cap b, ∀ u, x ∈ p.block u → home a = u ∨ home c = u

variable {D} {a c : BandId F} {b s : Bool}

theorem Connection.swap (h : Connection D a b c s) : Connection D c s a b := by
  exact ⟨h.1.symm,h.2.1.symm,fun x hx u m => (h.2.2 x (h.1.symm.subset hx) u m).symm⟩

theorem connect (d : Domain K) {t : Fin 3 → X} (hi : AffineIndependent ℝ t)
    (eq : p.block (home a) ∩ p.block (home c) = Tri t) (ne : home a ≠ home c)
    (same : (line D a).cap b = (line D c).cap s)
    (inc : (line D a).cap b ⊆ Assembly.relativeInterior (Tri t)) :
    Connection D a b c s := by
  refine ⟨same,ne,?_⟩
  intro x hx u hu
  by_cases e : home a = u
  · exact Or.inl e
  have sub : Tri t ⊆ p.block (home a) := eq.symm.subset.trans inter_subset_left
  have rev : Tri t ⊆ p.block (home c) := eq.symm.subset.trans inter_subset_right
  have hit := Assembly.relative_radial (inc hx)
  refine Or.inr (p.neighbor d hi _ _ _ sub rev ?_ ne e)
  intro y hy
  rcases hit.extend y hy with h|⟨z,hz,line⟩
  · exact h ▸ hu
  · exact ((p.block_meet d (home a) u).2 (sub hy) (sub hz)
      ⟨sub hit.member,hu⟩ line).1.2

variable (D)

theorem connection_left (d : Domain K) (i) :
    Connection D (link i false) false (arc i false 3) true := by
  refine connect d (ranks (p.passage_a i).1).1
    ((inter_comm _ _).trans (p.start_gate d i).1) (by simp [home,link,channel,arc,owner]) ?_
    (tube_windows (D i).a (p.passage_a i).1).1
  exact (straight_caps (D i).a.positive).1.trans
    ((D i).enter.cap_swap.symm.trans (bend_top (D i).l.positive).symm)

theorem connection_mid (d : Domain K) (i) :
    Connection D (link i false) true (link i true) false := by
  refine connect d (ranks (p.passage_a i).1).2 (p.mid_gate d i).1
    (by simp [home,link,channel]) ?_ (tube_windows (D i).a (p.passage_a i).1).2
  exact (straight_caps (D i).a.positive).2.trans
    ((D i).middle.cap_swap.trans (straight_caps (D i).b.positive).1.symm)

theorem connection_right (d : Domain K) (i) :
    Connection D (link i true) true (arc i true 3) true := by
  refine connect d (ranks (p.passage_b i).1).2 (p.finish_gate i).1
    (by simp [home,link,channel,arc,owner]) ?_ (tube_windows (D i).b (p.passage_b i).1).2
  exact (straight_caps (D i).b.positive).2.trans
    ((D i).leave.cap_swap.trans (bend_top (D i).r.positive).symm)

end Plan
end PolyHex.Prescribed.Unnumbered.Pairing
