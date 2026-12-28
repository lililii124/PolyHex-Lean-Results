import BinaryFields

namespace PolyHex.Prescribed.Unnumbered.Wire
namespace Field
variable {α : Type} (c : Field α)

def pack : (n : ℕ) → (Fin n → α) → Bits
  | 0, _ => []
  | n+1, v => c.emit (v 0) ++ pack n (fun i => v i.succ)

def scan : (n : ℕ) → Bits → Read (Fin n → α)
  | 0, s => ⟨Fin.elim0,s,0⟩
  | n+1, s =>
    let a := c.read s
    let b := scan n a.rest
    ⟨Fin.cons a.val b.val,b.rest,a.ticks+b.ticks⟩

theorem scan_pack (n : ℕ) (v : Fin n → α) (s : Bits) :
    c.scan n (c.pack n v ++ s) = ⟨v,s,(c.pack n v).length⟩ := by
  induction n with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → α) = v := funext fun i => i.elim0
    simp [scan,pack,e]
  | succ n ih =>
    have e : Fin.cons (α:=fun _ => α) (v 0) (fun i => v i.succ) = v := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [pack,List.append_assoc,scan,c.roundtrip,ih,e,List.length_append]

theorem count (n : ℕ) (v : Fin n → α) : n ≤ (c.pack n v).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack,List.length_append]
    have := c.pos (v 0)
    specialize ih (fun i => v i.succ)
    omega

theorem component (n : ℕ) (v : Fin n → α) (i : Fin n) :
    (c.emit (v i)).length ≤ (c.pack n v).length := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [pack,List.length_append]
    cases i using Fin.cases with
    | zero => omega
    | succ j => exact (ih (fun k => v k.succ) j).trans (Nat.le_add_left _ _)

def vector (n : ℕ) (pos : 0 < n) : Field (Fin n → α) where
  emit := c.pack n
  read := c.scan n
  roundtrip := c.scan_pack n
  pos v := pos.trans_le (c.count n v)

end Field
end PolyHex.Prescribed.Unnumbered.Wire
