import BinaryArrays

namespace PolyHex.Prescribed.Unnumbered
namespace Wire

def triplet := coord.vector 3 (by decide)
def quad (n : ℕ) (h : 0 < n) := (index n h).vector 4 (by decide)

def encode (w : HexInput) : Bits :=
  word w.nv ++ (word w.nf ++ (triplet.pack w.nv w.point ++
    if h : 0 < w.nv then (quad w.nv h).pack w.nf w.face else []))

def empty : HexInput := ⟨0,0,Fin.elim0,Fin.elim0⟩

def parser (s : Bits) : Read HexInput :=
  let v := number s
  let f := number v.rest
  let p := triplet.scan v.val f.rest
  if h : 0 < v.val then
    let q := (quad v.val h).scan f.val p.rest
    ⟨⟨v.val,f.val,p.val,q.val⟩,q.rest,v.ticks+(f.ticks+(p.ticks+q.ticks))⟩
  else ⟨empty,p.rest,v.ticks+(f.ticks+p.ticks)⟩

theorem roundtrip (w : HexInput) (s : Bits) :
    parser (encode w ++ s) = ⟨w,s,(encode w).length⟩ := by
  by_cases h : 0 < w.nv
  · simp only [encode,dif_pos h,List.append_assoc,List.length_append]
    unfold parser
    rw [number_word]
    dsimp only
    rw [number_word]
    dsimp only
    rw [Field.scan_pack]
    dsimp only
    rw [dif_pos h,Field.scan_pack]
  · have z : w = empty := by
      rcases w with ⟨n,f,p,q⟩
      change ¬0 < n at h
      obtain rfl : n = 0 := by omega
      cases f with
      | zero =>
        obtain rfl : p = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : q = Fin.elim0 := funext fun i => i.elim0
        rfl
      | succ f => exact (q 0 0).elim0
    subst w
    have e : encode empty = [false,false] := by
      simp [empty,encode,word,Nat.zero_bits,Field.pack]
    rw [e,List.cons_append,List.cons_append,List.nil_append]
    unfold parser
    rw [number]
    dsimp only
    rw [number]
    simp [Field.scan,empty]

theorem injective : Function.Injective encode := by
  intro a b h
  have e := roundtrip a []
  rw [h,roundtrip] at e
  exact congrArg Read.val e.symm

end Wire

def bitLength (w : HexInput) := (Wire.encode w).length

namespace Wire

theorem decode (w : HexInput) : parser (encode w) = ⟨w,[],bitLength w⟩ := by
  simpa only [List.append_nil,bitLength] using roundtrip w []

theorem nv (w : HexInput) : w.nv ≤ bitLength w := by
  have := triplet.count w.nv w.point
  simp only [bitLength,encode,List.length_append]
  omega

theorem nf (w : HexInput) : w.nf ≤ bitLength w := by
  by_cases h : 0 < w.nv
  · have := (quad w.nv h).count w.nf w.face
    simp only [bitLength,encode,dif_pos h,List.length_append]
    omega
  · have : w.nf = 0 := by
      by_contra ne
      have := (w.face ⟨0,Nat.pos_of_ne_zero ne⟩ 0).isLt
      omega
    omega

theorem digits (w : HexInput) (i j) :
    (w.point i j).num.natAbs.size ≤ bitLength w ∧ (w.point i j).den.size ≤ bitLength w := by
  have a := triplet.component w.nv w.point i
  have b := coord.component 3 (w.point i) j
  change (coord.pack 3 (w.point i)).length ≤ _ at a
  rw [coord_length] at b
  simp only [bitLength,encode,List.length_append]
  omega

end Wire
end PolyHex.Prescribed.Unnumbered
