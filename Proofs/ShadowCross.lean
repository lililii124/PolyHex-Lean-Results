import ShadowRegion

namespace PolyHex.Prescribed.Unnumbered.PL.Winding
open Set Cubical BoundaryQuads
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

namespace Planes
variable {p : Apex Q} (P : Planes p) {x : X}

/-- The odd-coverage value switches across a generic sheet exactly
when the sheet belongs to the original grid. -/
theorem switch (simple : Simple P.L P.d x) {i} (_t : x ∈ p.tile i)
    {U : Set X} (o : IsOpen U) (cv : Convex ℝ U) (m : x ∈ U)
    (flat : ∀ w ∈ U, ∀ f, w ∈ frontier (p.cell f) → P.L i w = P.d i)
    (near : ∀ w ∈ U, ∀ f, w ∈ frontier (p.cell f) → x ∈ frontier (p.cell f))
    {y z} (a : y ∈ U) (b : z ∈ U) (hy : P.L i y ≠ P.d i) (hz : P.L i z ≠ P.d i) :
    p.value y + p.value z =
      if (P.L i y < P.d i ↔ P.L i z < P.d i) then 0 else bit (x ∈ frontier K) := by
  classical
  have row (f) : bit (y ∈ p.cell f) + bit (z ∈ p.cell f) =
      if (P.L i y < P.d i ↔ P.L i z < P.d i) then 0 else bit (x ∈ frontier (p.cell f)) := by
    by_cases k : x ∈ frontier (p.cell f)
    · have eq := Decode.sides o cv m (p.domain f) k (P.nz i) (P.d i)
        (fun w h => flat w h f) a b hy hz
      split
      · exact zero_pair.mpr (bit_eq.mpr (eq.mpr (by assumption)))
      rw [bit_of k]
      exact opposite_pair.mpr (fun v => (by assumption : ¬ (P.L i y < P.d i ↔ P.L i z < P.d i)) (eq.mp (bit_eq.mp v)))
    have e := Decode.constant (p.domain f).compact.isClosed cv.isPreconnected
      (fun w h n => k (near w h f n)) a b
    rw [zero_pair.mpr (bit_eq.mpr e),bit_not k,ite_self]
  unfold Apex.value
  rw [← Finset.sum_add_distrib]
  simp_rw [row]
  by_cases e : P.L i y < P.d i ↔ P.L i z < P.d i
  · simp [e]
  simp only [if_neg e]
  exact P.jump simple

theorem forward (simple : Simple P.L P.d x) (h : x ∈ frontier p.region) :
    x ∈ frontier K := by
  obtain ⟨i,t⟩ := p.covered h
  obtain ⟨U,o,c,m,flat,near⟩ := P.window simple i t
  have k : x ∈ closure p.oddPart := p.compact.isClosed.frontier_subset h
  have l : x ∈ closure p.regionᶜ := by rw [closure_compl]; exact h.2
  obtain ⟨y,hy,a,r⟩ := Decode.off_in p.odd_open o m k (P.nz i) (P.d i)
  obtain ⟨z,hz,b,s⟩ := Decode.off_in p.compact.isClosed.isOpen_compl o m l (P.nz i) (P.d i)
  have neq : p.value y + p.value z ≠ 0 := fun e =>
    s ((p.inside fun f n => hz (flat z b f n)).mpr ((zero_pair.mp e).symm.trans r.2))
  by_contra miss
  apply neq
  rw [P.switch simple t o c m flat near a b hy hz,bit_not miss,ite_self]

end Planes

end PolyHex.Prescribed.Unnumbered.PL.Winding
