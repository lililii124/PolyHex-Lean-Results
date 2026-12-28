import CommonExchange
import LocalWeights
import LocalRest

namespace PolyHex.Prescribed.Unnumbered.LocalScheme.Patch
open Set Projection
noncomputable section

def project {S U : Set X} {ts : Table} {n : ℕ} {v : ℕ → X}
    {C : TetCover ts.length (closure (interior S \ U))}
    (p : Placed n ts C v) {c : ℕ → ℕ} (all : usesAll n ts = true)
    (check : ∀ t ∈ ts, Checked n c t) (ok : Solvable RealWeights.arithmetic c ts)
    (e : H ≃ₗ[ℝ] H) (pos : PositiveOn e.toLinearMap S)
    (cl : IsCompact S) (cv : Convex ℝ S) (sub : U ⊆ S) : Patch where
  P := F e.toLinearMap '' S
  R := closure (interior (F e.toLinearMap '' S) \ F e.toLinearMap '' U)
  sub := closure_minimal (diff_subset.trans interior_subset)
    (cl.image_of_continuousOn (continuousOn_F pos)).isClosed
  cv := image_convex pos cv
  n := n
  c := c
  ts := ts
  points := F e.toLinearMap ∘ v
  C := C.mapRest e pos cl sub
  place := p.project all e pos cl sub
  check := check
  solver := ok
  all := all

def unitTable : Table := [(0,1,2,3)]
def singleColor := Gluing.Counts.passageColor 3

theorem single_checked : ∀ t ∈ unitTable, Checked 4 singleColor t := by
  have h : unitTable.all (fun t => decide (Checked 4 singleColor t)) = true := rfl
  exact fun t ht => of_decide_eq_true (List.all_eq_true.mp h t ht)

theorem single_solve : Solvable RealWeights.arithmetic singleColor unitTable := by
  exact certify _ [] rfl rfl

def expand (v : Fin 4 → X) (j : ℕ) := if h : j < 4 then v ⟨j,h⟩ else v 0

def ordinary {v : Fin 4 → X} (hv : AffineIndependent ℝ v) : Patch where
  P := Tet v
  R := Tet v
  sub := Subset.rfl
  cv := convex_convexHull ℝ _
  n := 4
  c := singleColor
  ts := unitTable
  points := expand v
  C := TetCover.single hv
  place := by
    constructor
    · intro i hi j hj eq
      change i < 4 at hi
      change j < 4 at hj
      rw [expand,dif_pos hi,expand,dif_pos hj] at eq
      exact congrArg Fin.val (hv.injective eq)
    · intro i
      have z : i = ⟨0,Nat.zero_lt_succ 0⟩ := (by decide : ∀ j : Fin 1, j = 0) i
      subst i
      funext k
      fin_cases k <;> rfl
  check := single_checked
  solver := single_solve
  all := rfl

def charge (B : Patch) := budget B.c B.ts

theorem ordinary_charge {v : Fin 4 → X} (hv : AffineIndependent ℝ v) :
    (ordinary hv).charge = 258 := rfl

end
end PolyHex.Prescribed.Unnumbered.LocalScheme.Patch
