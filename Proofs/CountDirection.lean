import MachineLoops
import RayMembership
import VertexList

namespace PolyHex.Prescribed.Unnumbered.CPU
open RatGeom
variable {I : Type}

def masks (l : List I) : List (I ⊕ I × I) :=
  l.map Sum.inl ++ l.flatMap fun i => l.map fun j => Sum.inr (i,j)

theorem masks_cover (l : List I) (h : ∀ i, i ∈ l) (k) : k ∈ masks l := by
  rcases k with i|⟨i,j⟩ <;> simp [masks,h]

def maskCount (m : ℕ) := m+m*m

theorem masks_len (l : List I) : (masks l).length = maskCount l.length := by
  have line (v : List I) :
      (v.flatMap fun i => l.map fun j => (Sum.inr (i,j) : I ⊕ I × I)).length =
        v.length * l.length := by
    induction v with
    | nil => simp
    | cons a v ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_cons,Nat.succ_mul,
        add_comm]
  rw [masks,List.length_append,List.length_map,line,maskCount]

def valid (u : Point) (n : ℕ) : Bool := decide (u ≠ 0 → dot u (ray n) ≠ 0)

def look (l : List Point) : ℕ → Bill ℕ
  | 0 => ⟨0,1⟩
  | n+1 =>
    let t := every l (fun p => valid p n)
    if t.out then ⟨n,t.ticks+1⟩ else
      let r := look l n
      ⟨r.out,r.ticks+(t.ticks+1)⟩

theorem look_bound (l : List Point) (n : ℕ) :
    (look l n).ticks ≤ 1+n*(l.length+2) := by
  induction n with
  | zero => simp [look]
  | succ n ih =>
    rw [look,Nat.succ_mul]
    split <;> simp only [every] <;> omega

theorem look_eq [Fintype I] (g : I → Point) (l : List I) (h : ∀ i, i ∈ l) (n : ℕ) :
    (look (l.map g) n).out = pick g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (every (l.map g) (fun p => valid p n)).out = true ↔ check g n = true := by
      simp [every,valid,List.all_eq_true,h,check]
      simp [imp_iff_not_or]
    rw [look,pick]
    split
    · rename_i p
      rw [if_pos (e.mp p)]
    · rename_i p
      rw [if_neg (mt e.mpr p)]
      exact ih

/-- Store both triangle planes and their three edge planes per face. -/
def stored (w : HexInput) : CutGrid.Index w.nf → Wall :=
  let t := Elim.tab fun i => Elim.tab fun j =>
    (wall w ((i,false),j),wall w ((i,true),j))
  fun k => if k.1.2 then (t k.1.1 k.2).2 else (t k.1.1 k.2).1

theorem stored_eq (w : HexInput) : stored w = wall w := by
  funext ⟨⟨i,b⟩,j⟩
  cases b <;> simp [stored,Elim.tab_eq]

def aimWork (w : HexInput) (x : Point) : Bill Point :=
  let d := cuts w.nf
  let f := stored w
  let u := (masks d).map (fun k => Elim.tab (avoid f x k))
  let a := look u (2*u.length+1)
  ⟨ray a.out,2*(d.length+1)+3*(u.length+1)+a.ticks+1⟩

def aimSteps (m : ℕ) :=
  let z := maskCount m
  2*(m+1)+3*(z+1)+(1+(2*z+1)*(z+2))+1

theorem aim_cost (w : HexInput) (x : Point) :
    (aimWork w x).ticks ≤ aimSteps (8*w.nf) := by
  let d := cuts w.nf
  let u := (masks d).map (fun k => Elim.tab (avoid (stored w) x k))
  have e : u.length = maskCount (8*w.nf) := by
    simp only [u,d,List.length_map,masks_len,cuts_count]
  have h := look_bound u (2*u.length+1)
  change 2*(d.length+1)+3*(u.length+1)+(look u (2*u.length+1)).ticks+1 ≤ _
  apply (Nat.add_le_add_right (Nat.add_le_add_left h _) _).trans
  rw [e,show d.length = _ from cuts_count w.nf]
  exact le_rfl

theorem aim_value (w : HexInput) (x : Point) : (aimWork w x).out = aim (wall w) x := by
  have a : maskCount (8*w.nf) =
      Fintype.card (CutGrid.Index w.nf ⊕ CutGrid.Index w.nf × CutGrid.Index w.nf) := by
    simp only [CutGrid.Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,maskCount]
    ring
  simp only [aimWork,stored_eq,Elim.tab_eq,List.length_map,masks_len,cuts_count,a,
    look_eq _ _ (masks_cover _ present),aim,direction]

end PolyHex.Prescribed.Unnumbered.CPU
