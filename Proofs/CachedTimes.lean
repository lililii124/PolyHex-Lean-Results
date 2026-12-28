import CountInside
import SampleWidths

namespace PolyHex.Prescribed.Unnumbered.RatGeom

structure Crossing where
  slope : ℚ
  delta : ℚ
  instant : ℚ
  normal : Point

def stamp (x v : Point) (a : Wall) : Crossing :=
  let p := a.value v
  let q := gap a x
  ⟨p,q,q/p,Elim.tab a.n⟩

def safePair (a b : Crossing) :=
  if a.instant = b.instant then decide (a.delta • b.normal = b.delta • a.normal)
  else true

def screen (d : List Crossing) :=
  d.all fun a => decide (a.slope ≠ 0) && d.all (safePair a)

theorem pair_dot (a b : Wall) (x v : Point) :
    dot (pairNormal a b x) v = gap a x * b.value v - gap b x * a.value v := by
  simp only [pairNormal,dot,Wall.value,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem screen_ok (w : HexInput) (x : Point) (k : ℕ)
    (h : screen ((cuts w.nf).map (fun i => stamp x (ray k) (wall w i))) = true) :
    check (avoid (wall w) x) k = true := by
  let t (i) := stamp x (ray k) (wall w i)
  have line (i) : (wall w i).value (ray k) ≠ 0 ∧ ∀ j, safePair (t i) (t j) = true := by
    have e := List.all_eq_true.mp h (t i) (List.mem_map.mpr ⟨i,present i,rfl⟩)
    rw [Bool.and_eq_true] at e
    exact ⟨of_decide_eq_true e.1,fun j => List.all_eq_true.mp e.2 _ (List.mem_map.mpr ⟨j,present j,rfl⟩)⟩
  apply decide_eq_true
  rintro (i|⟨i,j⟩) ne
  · exact (line i).1
  intro bad
  change dot (pairNormal (wall w i) (wall w j) x) (ray k) = 0 at bad
  have e : (t i).instant = (t j).instant := by
    rw [pair_dot,sub_eq_zero] at bad
    exact (div_eq_div_iff (line i).1 (line j).1).mpr bad
  have p := (line i).2 j
  rw [safePair,if_pos e,decide_eq_true_eq] at p
  simp only [t,stamp,Elim.tab_eq] at p
  exact ne (sub_eq_zero.mpr p)

def lastIndex (f : ℕ) := 2 * (8*f + (8*f)*(8*f))

def firstTry (w : HexInput) (x : Point) : Bool :=
  let v := ray (lastIndex w.nf)
  screen ((cuts w.nf).map (fun i => stamp x v (wall w i)))

def fastAim (w : HexInput) (x : Point) : Point :=
  if firstTry w x then ray (lastIndex w.nf) else (CPU.aimWork w x).out

theorem fastAim_eq (w : HexInput) (x : Point) : fastAim w x = aim (wall w) x := by
  rw [fastAim]
  split
  · rename_i h
    have p := screen_ok w x (lastIndex w.nf) h
    rw [aim,direction,trial_count]
    change ray (lastIndex w.nf) =
      ray (pick (avoid (wall w) x) (lastIndex w.nf+1))
    rw [pick,if_pos p]
  · exact CPU.aim_value w x

def fastInside (w : HexInput) (x : Point) : Bool :=
  boundary w x || (CPU.crossing w x (fastAim w x)).out % 2 == 1

theorem fastInside_eq (w : HexInput) (x : Point) : fastInside w x = inside w x := by
  rw [fastInside,fastAim_eq,(CPU.crossing_spec w x _).1,inside]

end PolyHex.Prescribed.Unnumbered.RatGeom
