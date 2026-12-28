import FreeHinges

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {L : ↥C → X → ℝ}

namespace Rise

variable (p : Rise L) (m : Mesh K B C) (cv : Convex ℝ K)
include p m cv

theorem ascent (A : ↥C) {y : X} (yk : y ∈ K) (out : y ∉ A.val) :
    ∃ D : ↥C, L A y < L D y := by
  obtain ⟨D,edge,x,hx,w,line,hd,ha⟩ := Across.neighbor m cv A yk out
  have gt := p.strict A D edge w hd ha
  obtain ⟨a,b,_,hb,s,rfl⟩ := line
  rw [(p.aff A).2 _ _ _ _ s,(p.aff D).2 _ _ _ _ s,p.along A D edge _ hx] at gt
  exact ⟨D,(mul_lt_mul_iff_of_pos_left hb).mp (lt_of_add_lt_add_left gt)⟩

theorem global_le (A D : ↥C) (x : X) (hx : x ∈ D.val) : L A x ≤ L D x := by
  classical
  have inc : interior D.val ⊆ {y | L A y ≤ L D y} := by
    intro y h
    have ne : (Finset.univ : Finset ↥C).Nonempty := ⟨A,Finset.mem_univ _⟩
    obtain ⟨J,_,e⟩ := Finset.exists_max_image Finset.univ (fun G => L G y) ne
    have j : y ∈ J.val := by
      by_contra out
      obtain ⟨G,lt⟩ := p.ascent m cv J (within m D.property (interior_subset h)) out
      exact lt.not_le (e G (Finset.mem_univ _))
    change L A y ≤ L D y
    rw [Across.private_interior m h j]
    exact e A (Finset.mem_univ _)
  have t := Residue.regular_convex (m.compact _ D.property).isClosed
    (m.convex _ D.property) (m.full D.property)
  exact closure_minimal inc (isClosed_le (p.aff A).1 (p.aff D).1) (t.symm.subset hx)

theorem realize (d : Domain K) : ∃ h, Coherent K C h := by
  classical
  have cmp (A D : ↥C) (x) (hx : x ∈ D.val) :
      L A x ≤ L D x ∧ (x ∉ A.val → L A x < L D x) := by
    refine ⟨p.global_le m cv A D x hx,fun out => ?_⟩
    obtain ⟨G,lt⟩ := p.ascent m cv A (within m D.property hx) out
    exact lt.trans_le (p.global_le m cv G D x hx)
  have point {x : X} (hx : x ∈ K) : ∃ A : ↥C, x ∈ A.val := by
    obtain ⟨A,a,u⟩ := (m.cover x).mp hx
    exact ⟨⟨A,a⟩,u⟩
  obtain ⟨x,hx⟩ := d.connected.nonempty
  obtain ⟨A,_⟩ := point hx
  have ne : (Finset.univ : Finset ↥C).Nonempty := ⟨A,Finset.mem_univ _⟩
  let h := fun z => Finset.univ.sup' ne (fun D => L D z)
  have major (D z) : L D z ≤ h z :=
    Finset.le_sup' (fun G => L G z) (Finset.mem_univ D)
  have hit (D : ↥C) (z) (hz : z ∈ D.val) : h z = L D z :=
    le_antisymm (Finset.sup'_le ne _ (fun G _ => (cmp G D z hz).1)) (major _ _)
  have cont : ContinuousOn h K := by
    apply continuousOn_iff_isClosed.mpr
    intro T cl
    refine ⟨⋃ D : ↥C, L D ⁻¹' T ∩ D.val,
      isClosed_iUnion_of_finite fun D => (cl.preimage (p.aff D).1).inter
        (m.compact _ D.property).isClosed,?_⟩
    ext z
    simp only [mem_inter_iff,mem_iUnion,mem_preimage]
    constructor
    · rintro ⟨hz,k⟩
      obtain ⟨D,v⟩ := point k
      rw [hit D z v] at hz
      exact ⟨⟨D,hz,v⟩,k⟩
    · rintro ⟨⟨D,hz,v⟩,k⟩
      rw [hit D z v]
      exact ⟨hz,k⟩
  refine ⟨h,cont,⟨cv,?_⟩,?_⟩
  · intro u _ v _ a b ha hb ab
    apply Finset.sup'_le ne
    intro D _
    rw [(p.aff D).2 _ _ _ _ ab]
    exact add_le_add (mul_le_mul_of_nonneg_left (major _ _) ha)
      (mul_le_mul_of_nonneg_left (major _ _) hb)
  · intro U hu
    let J : ↥C := ⟨U,hu⟩
    refine ⟨_,p.aff J,fun z _ => major J z,?_⟩
    ext z
    refine ⟨fun m' => ?_,fun g => ⟨within m hu g,hit J z g⟩⟩
    obtain ⟨D,v⟩ := point m'.1
    exact by_contra fun out => (cmp J D z v).2 out |>.ne ((m'.2).symm.trans (hit D _ v))

end Rise

end PolyHex.Prescribed.Unnumbered.Lift
