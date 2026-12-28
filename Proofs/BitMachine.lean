import MachinePolynomial
import RegisterSizes

namespace PolyHex.Prescribed.Unnumbered
namespace CPU
open RatGeom

/-- Padded word model. A stored scalar is a pair of signed integers.
The arithmetic slot has room for the geometric registers, the address
slot can also count all instructions, and sign and guard bits are extra.
All widths depend only on the number of input bits. -/
def wordBits (l : ℕ) := width l + clock l + 4

/-- Per fixed-format instruction, including loads, stores and control.
The model charges quadratic bit cost even for moves. No gcd instruction
is needed with signed unreduced fractions. -/
def tariff (l : ℕ) := wordBits l * wordBits l

def bitRun (s : Wire.Bits) : Bill Bool :=
  let r := execute s
  ⟨r.out,r.ticks * tariff s.length⟩

theorem word_capacity (w : HexInput) :
    (execute (Wire.encode w)).ticks < 2^(wordBits (bitLength w)) ∧
    (∀ q, Register w q →
      q.num.natAbs.size + 1 ≤ wordBits (bitLength w) ∧ q.den.size + 1 ≤ wordBits (bitLength w)) ∧
    (∀ q r, Register w q → Register w r →
      (q-r).num.natAbs.size + 1 ≤ wordBits (bitLength w) ∧
      (q-r).den.size + 1 ≤ wordBits (bitLength w)) := by
  refine ⟨?_,?_,?_⟩
  · apply lt_trans _ (nat_bound _)
    have h := timing w
    unfold wordBits
    omega
  · intro q h
    obtain ⟨a,b⟩ := h.sizes
    unfold wordBits
    omega
  · intro q r h e
    obtain ⟨a,b⟩ := h.comparison e
    unfold wordBits
    omega

theorem word_polynomial : Major (fun w => wordBits (bitLength w)) wordBits := by
  have m := (Major.const 8).mul Major.length
  have t := ((Major.const 2).mul (m.add (m.mul m))).add (Major.const 1)
  have b := (Major.length.add t).add (Major.const 4)
  have v := (Major.const 1000000).mul b
  exact (v.add Major.execution.padded).add (Major.const 4)

theorem bitRun_value (w : HexInput) : (bitRun (Wire.encode w)).out = decideHex w :=
  (executed w).1

end CPU

/-- Cost of the verified implementation of 'decideHex', starting at
the bit stream. This does not measure Lean VM instruction counts. -/
def cost (w : HexInput) : ℕ := (CPU.bitRun (Wire.encode w)).ticks

theorem encoded_hex_correct (w : HexInput) (K B) (h : Represents w K B) :
    (CPU.bitRun (Wire.encode w)).out = true ↔ ∃ C, Mesh K B C := by
  rw [CPU.bitRun_value,decide_hex_correct w K B h]

theorem all_encoded_cost :
    ∃ a k : ℕ, ∀ w : HexInput, cost w ≤ a*(1+bitLength w)^k :=
  (CPU.Major.execution.mul (CPU.word_polynomial.mul CPU.word_polynomial)).bound

theorem decide_hex_polytime :
    ∃ a k : ℕ, ∀ w : HexInput, ValidInput w → cost w ≤ a*(1+bitLength w)^k := by
  obtain ⟨a,k,p⟩ := all_encoded_cost
  exact ⟨a,k,fun w _ => p w⟩

end PolyHex.Prescribed.Unnumbered
