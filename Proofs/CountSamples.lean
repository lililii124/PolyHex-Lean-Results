import CountVertices
import CountInside
import SampleMatrix

namespace PolyHex.Prescribed.Unnumbered.CPU
open RatGeom

def samples (w : HexInput) : Bill (List Point) :=
  let c := generate w
  let p := select (inWork w) c.out
  let l := (List.finRange w.nv).map w.point ++ p.out
  let u := unique l
  ⟨u.out,c.ticks+p.ticks+2*(w.nv+1)+u.ticks⟩

def sampleSteps (n f : ℕ) :=
  let m := (8*f)^3
  genSteps (8*f)+(1+m*(inSteps f+1))+2*(n+1)+(1+(n+m)*(n+m))

theorem samples_spec (w : HexInput) :
    (samples w).out = inventory w ∧ (samples w).ticks ≤ sampleSteps w.nv w.nf := by
  let p := select (inWork w) (generate w).out
  let l := (List.finRange w.nv).map w.point ++ p.out
  have eq : p.out = (candidates w).filter (inside w) := by
    simp only [p,(generated w).1,select_value _ _ (in_value w)]
  have len : l.length ≤ w.nv+(8*w.nf)^3 := by
    rw [show l = (List.finRange w.nv).map w.point ++ p.out from rfl,eq,List.length_append,
      List.length_map,List.length_finRange]
    exact Nat.add_le_add_left ((List.length_filter_le _ _).trans (candidate_count w)) _
  have b : p.ticks ≤ 1+(8*w.nf)^3*(inSteps w.nf+1) := by
    unfold p
    rw [(generated w).1]
    exact (select_cost _ (in_cost w) _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (candidate_count w)) _)
  have c := (unique_bound l).trans (Nat.add_le_add_left (Nat.mul_le_mul len len) _)
  constructor
  · change (unique l).out = _
    rw [unique_eq]
    unfold l
    rw [eq]
    rfl
  · change (generate w).ticks+p.ticks+2*(w.nv+1)+(unique l).ticks ≤ _
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (generated w).2 b) _) c

def sameQuad (w : HexInput) (x y z : Point) := someTest (List.finRange w.nf)
  fun i => onFace w i x && onFace w i y && onFace w i z

def sameSigns (w : HexInput) (x y z : Point) := every (cuts w.nf)
  fun i => compatible (wall w i) x y z

def gateWork (w : HexInput) (x y z : Point) : Bill Bool :=
  let c := sameQuad w x y z
  if c.out then ⟨true,c.ticks+1⟩ else
    let d := sameSigns w x y z
    if d.out then
      let r := inWork w ((3:ℚ)⁻¹ • (x+y+z))
      ⟨r.out,c.ticks+1+2*d.ticks+r.ticks+1⟩
    else ⟨false,c.ticks+1+2*d.ticks+1⟩

def gateSteps (f : ℕ) := f+1+1+2*(8*f+1)+inSteps f+1

theorem gate_value (w : HexInput) (x y z) :
    (gateWork w x y z).out = accepts w x y z := by
  have q : (sameQuad w x y z).out = decide
      (∃ i, onFace w i x = true ∧ onFace w i y = true ∧ onFace w i z = true) := by
    apply Bool.eq_iff_iff.mpr
    rw [sameQuad,some_ok _ (fun i => List.mem_finRange i),decide_eq_true_eq]
    simp only [Bool.and_eq_true,and_assoc]
  have e : (sameSigns w x y z).out = decide
      (∀ i, compatible (wall w i) x y z = true) := by
    apply Bool.eq_iff_iff.mpr
    rw [sameSigns,every_ok _ present,decide_eq_true_eq]
  simp only [gateWork,accepts,← q,← e,in_value]
  cases (sameQuad w x y z).out <;> cases (sameSigns w x y z).out <;> rfl

theorem gate_cost (w : HexInput) (x y z) :
    (gateWork w x y z).ticks ≤ gateSteps w.nf := by
  have t := in_cost w ((3:ℚ)⁻¹ • (x+y+z))
  simp only [gateWork,gateSteps,sameQuad,sameSigns,someTest,every,List.length_finRange,cuts_count]
  split_ifs <;> dsimp only <;> omega

end PolyHex.Prescribed.Unnumbered.CPU
