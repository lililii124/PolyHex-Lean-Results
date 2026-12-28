import BandEdges

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical LocalScheme
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q} (D : p.Charts)

theorem exterior_clear (d : Domain K) (i b) :
    Disjoint (Assembly.relativeInterior ((line D (arc i b 0)).cap false))
      (region (patches D)) := by
  let u := owner i b
  let a := arc i b 0
  let S := (Q.quad (p.index i b)).body
  have eq : (line D a).cap false = S := base_eq D i b
  have sub : S ⊆ p.block u :=
    eq.symm.subset.trans (((line D a).cap_sub false).trans (line_inside D d a))
  have sky : S ⊆ frontier K := fun x hx => (Q.skin x).mpr ⟨p.index i b,hx⟩
  have inside : p.block u ⊆ K := (p.parent u).trans
    ((subset_iUnion p.f.body (p.root u)).trans (p.f.total d).1.subset)
  have border : S ⊆ frontier (p.block u) := fun _ hx =>
    ⟨subset_closure (sub hx),fun h => (sky hx).2 (interior_mono inside h)⟩
  have only : Disjoint (Assembly.relativeInterior ((line D a).cap false))
      (patches D u).R := by
    rw [clip D d]
    exact (line D a).G.terminal 4 (p.block_convex u) (line_inside D d a)
      (fun y h => (footprint_mem D u y).mpr ⟨a,rfl,h⟩) (eq.subset.trans border)
  apply disjoint_left.mpr
  intro x hx hr
  obtain ⟨v,hv⟩ := mem_iUnion.mp hr
  have hit := (on_block D d v).subset ((patches D v).sub hv)
  have radial := Assembly.relative_radial
    (show x ∈ Assembly.relativeInterior S from eq ▸ hx)
  have all : S ⊆ p.block v := by
    intro y hy
    rcases radial.extend y hy with e|⟨z,hz,w⟩
    · exact e ▸ hit
    · exact ((p.block_meet d u v).2 (sub hy) (sub hz) ⟨sub radial.member,hit⟩ w).1.2
  have m : v = u := p.base_owner d i b v all
  exact disjoint_left.mp only hx (m ▸ hv)

def PairedEnd (a : BandId F) (b : Bool) :=
  ∃ c, a ≠ c ∧ (line D a).cap b ⊆ (line D c).body

theorem Connection.matched {D : p.Charts} {a b c s}
    (h : Connection D a b c s) : PairedEnd D a b :=
  ⟨c,fun z => h.2.1 (congrArg home z),h.1.subset.trans ((line D c).cap_sub s)⟩

theorem internal_ends (i b) {j k : Fin 4} (n : j.val + 1 = k.val) :
    PairedEnd D (arc i b j) true ∧ PairedEnd D (arc i b k) false := by
  have e : (line D (arc i b j)).cap true = (line D (arc i b k)).cap false :=
    (turn_meet (ramp_pos D i b) n).2
  have ne : arc i b j ≠ arc i b k := by
    have neq : j ≠ k := by omega
    simp [arc,neq]
  exact ⟨⟨_,ne,e.subset.trans ((line D _).cap_sub false)⟩,
    ⟨_,ne.symm,e.symm.subset.trans ((line D _).cap_sub true)⟩⟩

theorem ends (d : Domain K) (a : BandId F) (s : Bool) :
    Disjoint (Assembly.relativeInterior ((line D a).cap s)) (region (patches D)) ∨
      PairedEnd D a s := by
  rcases a with ⟨i,b,(_|j)⟩
  · right
    cases b <;> cases s
    · exact (connection_left D d i).matched
    · exact (connection_mid D d i).matched
    · exact (connection_mid D d i).swap.matched
    · exact (connection_right D d i).matched
  · cases s
    · by_cases lo : j = 0
      · subst j
        exact Or.inl (exterior_clear D d i b)
      obtain ⟨k,h⟩ := (by decide : ∀ j : Fin 4, j ≠ 0 → ∃ k : Fin 4, k.val+1 = j.val) j lo
      exact Or.inr (internal_ends D i b h).2
    · right
      by_cases hi : j = 3
      · subst j
        cases b
        · exact (connection_left D d i).swap.matched
        · exact (connection_right D d i).swap.matched
      obtain ⟨k,h⟩ := (by decide : ∀ j : Fin 4, j ≠ 3 → ∃ k : Fin 4, j.val+1 = k.val) j hi
      exact (internal_ends D i b h).1

theorem installed (d : Domain K) : Installed Q (region (patches D)) (line D) :=
  ⟨global_cover D d,regular_region D d,clear_region D d,contacts D d,line_base D,ends D d⟩

include D in
theorem assembled (d : Domain K) :
    ∃ M : Output Q, M.H = F/2 * 32216 := line_refines D d (installed D d)

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
