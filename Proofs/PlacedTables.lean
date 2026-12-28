import LocalRefinement
import TilePack
import Mathlib.Data.List.GetD

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical TileCert
open Turns (Point)
noncomputable section

def physical (ps : List Point) (d : Point) (k : ℤ) (i : ℕ) : X :=
  (ps.getD i d).real k

def block (ps : List Point) (d : Point) (t : Row) : Block :=
  ⟨ps.getD t.1 d,ps.getD t.2.1 d,ps.getD t.2.2.1 d,ps.getD t.2.2.2 d⟩

theorem real_injective {k : ℤ} (hk : 0 < k) : Function.Injective (fun p : Point => p.real k) := by
  have kn : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have one {x y : ℤ} (h : (x : ℝ) / k = y / (k : ℝ)) : x = y :=
    Int.cast_injective (show (x : ℝ) = (y : ℝ) from by
      have h' := congrArg (fun z : ℝ => z * (k : ℝ)) h
      simpa only [div_mul_cancel₀ _ kn] using h')
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ e
  have ax : a = x := one (congrFun e 0)
  have by' : b = y := one (congrFun e 1)
  have cz : c = z := one (congrFun e 2)
  rw [ax,by',cz]

/-- Compare integer points using the upstream Boolean certificate. -/
def pointEq : DecidableEq Point := fun x y =>
  decidable_of_iff (same x y = true) (same_iff x y)

theorem placed {ts : Table} {R : Set X} {C : TetCover ts.length R}
    {ps : List Point} {d : Point} {k : ℤ} (hk : 0 < k) (h : ps.Nodup)
    (atSlot : ∀ i, C.v i = ((ts.map (block ps d)).get
      (Fin.cast ((List.length_map ts (block ps d)).symm) i)).real k) :
    Placed ps.length ts C (physical ps d k) := by
  constructor
  · intro a ha b hb eq
    have e : ps.getD a d = ps.getD b d := real_injective hk eq
    have m : ps.get ⟨a,ha⟩ = ps.get ⟨b,hb⟩ := by
      change a < ps.length at ha
      change b < ps.length at hb
      rw [List.getD_eq_getElem ps d ha,List.getD_eq_getElem ps d hb] at e
      exact e
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp h m)
  · intro i
    rw [atSlot,List.get_eq_getElem,List.getElem_map]
    funext j
    fin_cases j <;> rfl

end
end PolyHex.Prescribed.Unnumbered.LocalScheme
