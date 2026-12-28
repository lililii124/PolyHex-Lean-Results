import SampleNecessity

namespace PolyHex.Prescribed.Unnumbered.RatGeom
open Set Cubical BoundaryQuads Sampling
variable {K : Set X} {B : Finset Tuple} {F q : ℕ} {Q : Grid K F q} {w : HexInput}

theorem extension (w : HexInput) (a : Fin (size w) → Fin (size w) → Bool) :
    ∃ φ : X → X → Bool, ∀ i j, φ (place w i) (place w j) = a i j := by
  classical
  let φ (x y : X) := if h : x ∈ range (place w) then
    if k : y ∈ range (place w) then a h.choose k.choose else false else false
  refine ⟨φ,fun i j => ?_⟩
  have x : place w i ∈ range (place w) := mem_range_self i
  have y : place w j ∈ range (place w) := mem_range_self j
  unfold φ
  rw [dif_pos x,dif_pos y,distinct w x.choose_spec,distinct w y.choose_spec]

theorem bits_of_matrix (d : Domain K) (N : Names Q w)
    {a : Fin (size w) → Fin (size w) → Bool} (sym : ∀ i j, a i j = a j i)
    (h : (table w).Equations a) :
    ∃ φ, Sampling.Bits Q (range (place w)) (Gate N.planes) φ := by
  obtain ⟨φ,decode⟩ := extension w a
  refine ⟨φ,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [decode,decode,sym]
  · intro j
    obtain ⟨i,k,c⟩ := N.edge j
    have e := h.1 (finProdFinEquiv (i,k))
    rw [side_entry] at e
    rcases c with u|u
    · rw [u]
      exact (decode _ _).trans e
    · rw [u]
      exact (decode _ _).trans ((sym _ _).trans e)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ hit
    have ok := (N.accepts_iff d _ _ _).mpr hit
    have z := h.2.2 (encode _ (i,j,k)) 0 1 2
    rw [tri_entry w i j k ok] at z
    rw [Around,decode,decode,decode]
    exact z

theorem run_correct (h : Represents w K B) (l : Lists Q B) (N : Names Q w) :
    run w = true ↔ ∃ C, Mesh K B C := by
  rw [run_eq,TetTable.check,Bool.and_eq_true,beq_iff_eq,Elim.feasible_iff,TetTable.solvable]
  have count : w.nf = F := h.spec.2.symm.trans l.card
  constructor
  · rintro ⟨n,a,sym,e⟩
    have r := bits_of_matrix h.1 N sym e
    exact (finite_test N.planes h.1 l (finite_range (place w)) (N.sampled h.1) N.ends).mpr
      ⟨by rwa [← count],r⟩
  · rw [mesh_iff_cycles h.1 h.2.1,l.cycles,← Q.conditions_iff_unordered,
      Q.translation h.1.compact.isClosed]
    rintro ⟨n,b⟩
    obtain ⟨E⟩ := Singular.extend_singular b
    exact ⟨by rwa [count],_,fun _ _ => Marking.symmetric E _ _,matrix_of_mark h N E⟩

end PolyHex.Prescribed.Unnumbered.RatGeom

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads

/-- Boundary data alone. The correctness guarantee assumes the prescribed
legality promise. No validity test or meshing algorithm is included. -/
def decideHex (w : HexInput) : Bool := RatGeom.run w

theorem decide_hex_correct (w : HexInput) (K : Set X) (B : Finset Tuple)
    (h : Represents w K B) : decideHex w = true ↔ ∃ C, Mesh K B C := by
  obtain ⟨q,Q,l⟩ := h.2.1.grid
  obtain ⟨N⟩ := RatGeom.naming h l
  exact RatGeom.run_correct h l N

theorem decides : Decides decideHex := decide_hex_correct

end PolyHex.Prescribed.Unnumbered
