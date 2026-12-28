import ZonoSupports
import ZonoSkin
import SegmentSum

namespace PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
open Set Cubical BoundaryQuads
noncomputable section
open scoped Classical
variable {n : ℕ} (D : Data n) {B : Finset Tuple} {P Q : Form}

theorem panel_peak (a : Admissible D.solid B) {v : Tuple} (b : v ∈ B) :
    ∃ Q : Form, Q ≠ 0 ∧ body v = peak Q D.solid := by
  obtain ⟨q,rfl⟩ := (a.2.1.strict _ b).exists_quad
  have f : Facet D.solid q.body := (a.2.2.2.2 _).mpr ⟨_,b,rfl⟩
  obtain ⟨z,s,t⟩ := q.diagonals
  have u := q.convex.openSegment_subset (q.corners 0).1 (q.corners 2).1 s
  have fr : z ∈ frontier D.solid := (a.2.1.skin z).mpr ⟨_,b,u⟩
  obtain ⟨Q,nz,h⟩ := D.support_at a.2.2.1 a.1.connected.nonempty a.1.solid fr
  have m : z ∈ peak Q D.solid := ⟨f.1.2.2.2.1 u,h⟩
  have c := (exposed Q D.solid).convex a.2.2.1
  have e := (exposed Q D.solid).isExtreme
  exact ⟨Q,nz,f.2 _ ⟨⟨_,m⟩,not_flat a.1 nz,c,e⟩ (touches (g := q) f.1.2.2.2.1 e c m s t)⟩

def zeros (P : Form) := Finset.univ.filter fun j => P (D.edge j) = 0

theorem zero_iff {i} : i ∈ D.zeros P ↔ P (D.edge i) = 0 := by simp [zeros]

theorem two_zeros (nz : P ≠ 0) : (D.zeros P).card ≤ 2 := by
  by_contra! e
  obtain ⟨s,h,k⟩ := Finset.exists_subset_card_eq (show 3 ≤ (D.zeros P).card from e)
  obtain ⟨f,b⟩ := name_three k
  exact nz (D.kill_triple P f (fun i => D.zero_iff.mp (h ((b _).mp (mem_range_self i)))))

theorem common_zero (m : D.solid.Nonempty) (c : IsCompact D.solid)
    (h : peak P D.solid ⊆ peak Q D.solid) : D.zeros P ⊆ D.zeros Q := by
  intro j b
  obtain ⟨x,⟨t,l,rfl⟩,r⟩ := reaches P c m
  have z := D.zero_iff.mp b
  have hit : D.point t ∈ peak Q D.solid := h ⟨⟨t,l,rfl⟩,r⟩
  have w (a) (u : a ∈ Icc (0:ℝ) 1) : (a-t j) * Q (D.edge j) = 0 := by
    let y := D.point t + (a-t j) • D.edge j
    have k : y ∈ D.solid := (SumData.mk D.origin D.edge).adjust l j u
    have q : y ∈ peak Q D.solid := h ⟨k,fun p e => by
      unfold y
      rw [map_add,map_smul,z,smul_zero,add_zero]
      exact r _ e⟩
    have o : Q (D.point t) = Q y := le_antisymm (q.2 _ hit.1) (hit.2 _ q.1)
    unfold y at o
    rw [map_add,map_smul,smul_eq_mul] at o
    linarith
  exact D.zero_iff.mpr (by linarith only [w 0 (by simp),w 1 (by simp)])

end
end PolyHex.Prescribed.Unnumbered.Lift.Zono.Data
