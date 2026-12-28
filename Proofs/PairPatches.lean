import OrdinaryOrders
import ResidualTemplates
import PatchFamily

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical LocalScheme
noncomputable section

variable {K : Set X} {F q : ℕ} {Q : Grid K F q}
variable (p : Plan Q)

abbrev Charts := ∀ i, Frames (p.leftBase i) (p.rightBase i)

theorem charts (d : Domain K) : Nonempty p.Charts :=
  ⟨fun i => Classical.choice (p.fitted i d)⟩

def numbering : Fin 6 → Kind :=
  ![none,some (some 0),some (some 3),some none,some (some 1),some (some 2)]

theorem complete : ∀ k, ∃ l, numbering l = k := by decide

variable {p} (D : p.Charts)

def group (i : Fin (F/2)) : Fin 6 → LocalScheme.Patch :=
  ![turn (D i).left (D i).l.positive,
    tunnelA (D i).first (D i).a.positive,
    tunnelB (D i).last (D i).b.positive,
    turn (D i).right (D i).r.positive,
    LocalScheme.Patch.ordinary (p.plain_place i false).1,
    LocalScheme.Patch.ordinary (p.plain_place i true).1]

def patches (a : Fin (F/2) × Fin 6) := group D a.1 a.2

theorem carrier (d : Domain K) (i k) : (group D i k).P = p.piece i (numbering k) := by
  obtain ⟨a,b,c,e⟩ := p.realizes i d (D i)
  fin_cases k
  · exact a
  · exact b
  · exact c
  · exact e
  · exact (p.plain_place i false).2
  · exact (p.plain_place i true).2

theorem coarse_cover (d : Domain K) : (⋃ a, (patches D a).P) = K := by
  conv_rhs => rw [← p.covers d]
  ext x
  constructor
  · intro h
    obtain ⟨⟨i,k⟩,m⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨numbering k,(carrier D d i k).subset m⟩⟩
  · intro h
    obtain ⟨i,k,m⟩ := mem_iUnion₂.mp h
    obtain ⟨l,rfl⟩ := complete k
    exact mem_iUnion.mpr ⟨(i,l),(carrier D d i l).symm.subset m⟩

theorem charge (i) : (∑ k, (group D i k).charge) = 28896 := by
  have num : ∀ k, (group D i k).charge =
      (![11524,2666,2666,11524,258,258] : Fin 6 → ℕ) k := by
    intro k
    fin_cases k
    · exact turn_charge _ (D i).l.positive
    · exact (tunnels_charge _ (D i).a.positive).1
    · exact (tunnels_charge _ (D i).b.positive).2
    · exact turn_charge _ (D i).r.positive
    · exact LocalScheme.Patch.ordinary_charge _
    · exact LocalScheme.Patch.ordinary_charge _
  simp_rw [num]
  decide

theorem expense : total (patches D) = F/2 * 28896 := by
  change (∑ a, (patches D a).charge) = _
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ k, (group D i k).charge) = _
  simp [charge]

end
end PolyHex.Prescribed.Unnumbered.Pairing.Plan
