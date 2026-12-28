import Gluing
import RealWeights

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Gluing.Counts Weights

/-- Endpoints of every monochrome edge in increasing table order. -/
def sorted (a b : ℕ) : Edge := (min a b,max a b)
abbrev Face := Edge × ℕ
abbrev Cell := Edge × Edge
abbrev Rule := Cell × Bool × Bool

def vertices (t : Gluing.Counts.Tet) : List ℕ := [t.1,t.2.1,t.2.2.1,t.2.2.2]

def balance (color : ℕ → ℕ) (t : Gluing.Counts.Tet) : Option Cell :=
  match (vertices t).filter (fun i => color i == 0),
        (vertices t).filter (fun i => color i == 1) with
  | [a,b],[c,d] => some (sorted a b,sorted c d)
  | _,_ => none

def incident (u : Face) (t : Gluing.Counts.Tet) : Bool :=
  (vertices t).contains u.1.1 && (vertices t).contains u.1.2 &&
    (vertices t).contains u.2

/-- Multiplicity is counted in the original table, before any local subdivision. -/
def Inside (ts : List Gluing.Counts.Tet) (u : Face) : Prop :=
  ts.countP (incident u) = 2

def pivot (r : Rule) : Edge := if r.2.1 then r.1.2 else r.1.1
def other (r : Rule) : Edge := if r.2.1 then r.1.1 else r.1.2
def site (r : Rule) (b : Bool) : Face :=
  (pivot r,if b then (other r).2 else (other r).1)
def dst (r : Rule) := site r r.2.2
def src (r : Rule) := site r (!r.2.2)

def clean (u : Face) (rs : List Rule) : Bool :=
  rs.all fun r => u != src r && u != dst r

/-- Latest assignment first. No rule may overwrite a value on which an earlier
equation depends. Both endpoint weights are independent inputs. -/
def legal (ts : List Gluing.Counts.Tet) : List Rule → Bool
  | [] => true
  | r :: rs => ts.countP (incident (dst r)) == 2 && dst r != src r &&
      clean (dst r) rs && legal ts rs

def covers (cs : List Cell) (rs : List Rule) : Bool :=
  cs.all fun p => (rs.map Prod.fst).contains p

variable {W : Type}

def over (h : Face → W) (e g : Edge) : Pair W := ⟨h (e,g.1),h (e,g.2)⟩

def piece (w : Edge → Pair W) (h : Face → W) (p : Cell) : Piece W :=
  ⟨w p.1,w p.2,over h p.1 p.2,over h p.2 p.1⟩

def Fits (R : Arithmetic W) (w : Edge → Pair W) (h : Face → W) (r : Rule) : Prop :=
  Exchange R (w (other r)) (over h (pivot r) (other r))

def Solvable (R : Arithmetic W) (c : ℕ → ℕ) (ts : List Gluing.Counts.Tet) : Prop :=
  ∀ (w : Edge → Pair W) (a : Face → W), ∃ h : Face → W,
    (∀ u, ¬ Inside ts u → h u = a u) ∧
    ∀ t ∈ ts, ∀ p, balance c t = some p → Admits R (piece w h p)

end PolyHex.Prescribed.Unnumbered.LocalScheme
