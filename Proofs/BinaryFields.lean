import HexInput
import Mathlib.Data.Nat.Size

namespace PolyHex.Prescribed.Unnumbered.Wire

abbrev Bits := List Bool

/-- Each digit has a continuation bit. A single false terminates a word.
Digits occur in increasing order of significance. -/
def word (n : ℕ) : Bits := n.bits.foldr (fun b r => true :: b :: r) [false]

structure Read (α : Type) where
  val : α
  rest : Bits
  ticks : ℕ

def number : Bits → Read ℕ
  | true :: b :: r =>
    let t := number r
    ⟨Nat.bit b t.val,t.rest,2+t.ticks⟩
  | false :: r => ⟨0,r,1⟩
  | _ => ⟨0,[],1⟩

theorem word_size (n : ℕ) : (word n).length = 2 * n.size + 1 := by
  rw [← Nat.size_eq_bits_len]
  unfold word
  induction n.bits with
  | nil => rfl
  | cons b r ih => simp only [List.foldr_cons,List.length_cons]; omega

theorem number_word (n : ℕ) (s : Bits) :
    number (word n ++ s) = ⟨n,s,(word n).length⟩ := by
  induction n using Nat.binaryRec' with
  | z => simp [word,number]
  | f b n h ih =>
    have e : word (Nat.bit b n) = true :: b :: word n := by
      rw [word,Nat.bits_append_bit n b h]
      rfl
    rw [e,List.cons_append,List.cons_append,number,ih]
    simp only [List.length_cons,Read.mk.injEq, true_and]
    omega

structure Field (α : Type) where
  emit : α → Bits
  read : Bits → Read α
  roundtrip : ∀ x s, read (emit x ++ s) = ⟨x,s,(emit x).length⟩
  pos : ∀ x, 0 < (emit x).length

def index (n : ℕ) (hn : 0 < n) : Field (Fin n) where
  emit a := word a.val
  read s := let t := number s
            ⟨⟨t.val % n,Nat.mod_lt _ hn⟩,t.rest,t.ticks⟩
  roundtrip a s := by simp [number_word,Nat.mod_eq_of_lt a.isLt]
  pos a := by simp [word_size]

def signed (b : Bool) (n : ℕ) : ℤ := if b then -(n:ℤ) else n

theorem unpack (z : ℤ) : signed (decide (z < 0)) z.natAbs = z := by
  cases z with
  | ofNat n => simp [signed]
  | negSucc n =>
    have h : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    rw [signed,if_pos (decide_eq_true h)]
    rfl

def send (q : ℚ) : Bits := decide (q.num < 0) :: (word q.num.natAbs ++ word q.den)

def rational : Bits → Read ℚ
  | [] => ⟨0,[],0⟩
  | b :: s =>
    let p := number s
    let d := number p.rest
    ⟨Rat.divInt (signed b p.val) d.val,d.rest,p.ticks+d.ticks+1⟩

theorem read_send (q : ℚ) (s : Bits) :
    rational (send q ++ s) = ⟨q,s,(send q).length⟩ := by
  simp only [send,List.cons_append,List.append_assoc,rational,number_word,unpack,
    Rat.num_divInt_den,List.length_cons,List.length_append]

def coord : Field ℚ where
  emit := send
  read := rational
  roundtrip := read_send
  pos q := by simp [send]

theorem coord_length (q : ℚ) :
    (coord.emit q).length = 2*q.num.natAbs.size + 1 + (2*q.den.size+1) + 1 := by
  simp only [coord,send,List.length_cons,List.length_append,word_size]

end PolyHex.Prescribed.Unnumbered.Wire
