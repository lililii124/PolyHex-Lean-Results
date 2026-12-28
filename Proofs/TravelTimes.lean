import CachedTimes

namespace PolyHex.Prescribed.Unnumbered.RatGeom
variable {f : ℕ}

abbrev Times (f : ℕ) := CutGrid.Index f → Crossing

def times (w : HexInput) (x v : Point) : Times w.nf :=
  let t := Elim.tab fun i => Elim.tab fun j =>
    (stamp x v (wall w ((i,false),j)),stamp x v (wall w ((i,true),j)))
  fun k => if k.1.2 then (t k.1.1 k.2).2 else (t k.1.1 k.2).1

theorem times_eq (w : HexInput) (x v : Point) :
    times w x v = fun i => stamp x v (wall w i) := by
  funext ⟨⟨i,b⟩,j⟩
  cases b <;> simp [times,Elim.tab_eq]

def inHalf (d : Times f) (t : ℚ) (i : Fin f) (b : Bool) : Bool :=
  let a := fun j => d ((i,b),j)
  decide ((∀ j, (a j).delta ≤ t * (a j).slope) ∧ t * (a 0).slope = (a 0).delta)

def skinAt (d : Times f) (t : ℚ) := decide (∃ i, (inHalf d t i false || inHalf d t i true) = true)

def countAt (d : Times f) :=
  ((Finset.univ.image fun i => (d i).instant).filter
    fun t => 0 < t ∧ skinAt d t = true).card

theorem travel (a : Wall) (x v : Point) (t : ℚ) :
    a.value (x+t • v) = a.value x + t * a.value v := by
  simp only [Wall.value,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem half_at (w : HexInput) (x v : Point) (t : ℚ) (i) (b) :
    inHalf (times w x v) t i b = onHalf (half w i b) (x+t • v) := by
  simp only [inHalf,times_eq,stamp,wall,onHalf,gap,travel]
  congr 1
  apply propext
  refine and_congr (forall_congr' fun j => ?_) ?_
  · constructor <;> intro <;> linarith
  · constructor <;> intro <;> linarith

theorem skin_at (w : HexInput) (x v : Point) (t : ℚ) :
    skinAt (times w x v) t = boundary w (x+t • v) := by
  simp only [skinAt,boundary,onFace,half_at]

theorem count_at (w : HexInput) (x v : Point) :
    countAt (times w x v) = (encounters w x v).card := by
  have h : skinAt (times w x v) = fun t => boundary w (x+t • v) :=
    funext (skin_at w x v)
  rw [countAt,h,times_eq]
  rfl

def cachedInside (w : HexInput) (x : Point) : Bool :=
  let d := times w x (ray (lastIndex w.nf))
  skinAt d 0 || (if screen ((cuts w.nf).map d) then countAt d % 2 == 1
    else (CPU.crossing w x (CPU.aimWork w x).out).out % 2 == 1)

theorem cachedInside_eq (w : HexInput) (x : Point) : cachedInside w x = inside w x := by
  unfold cachedInside
  dsimp only
  rw [skin_at,zero_smul,add_zero,inside,← fastAim_eq,fastAim]
  have e : screen ((cuts w.nf).map (times w x (ray (lastIndex w.nf)))) = firstTry w x := by
    rw [times_eq]; rfl
  rw [e]
  split
  · rw [count_at]
  · rw [(CPU.crossing_spec w x _).1]

end PolyHex.Prescribed.Unnumbered.RatGeom
