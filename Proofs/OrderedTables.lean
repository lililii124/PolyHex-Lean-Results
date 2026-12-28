import PhysicalAssignments
import ResidueFill

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Set Cubical Gluing.Counts RealWeights TileRule

abbrev Row := Gluing.Counts.Tet
def node (t : Row) : Fin 4 → ℕ := ![t.1,t.2.1,t.2.2.1,t.2.2.2]
def labels (c : ℕ → ℕ) (t : Row) : Fin 4 → Bool := fun i => c (node t i) == 1

def findAt (t : Row) (x : ℕ) : Fin 4 :=
  if x = t.1 then 0 else if x = t.2.1 then 1 else if x = t.2.2.1 then 2 else 3

def seq (p : Cell) : Fin 4 → ℕ := ![p.1.1,p.1.2,p.2.1,p.2.2]
def perm (c : ℕ → ℕ) (t : Row) : Fin 4 → Fin 4 :=
  match balance c t with
  | some p => findAt t ∘ seq p
  | none =>
    let b := labels c t
    if b 0 != b 1 then
      if b 0 == b 2 then ![0,2,3,1] else ![1,2,3,0]
    else if b 0 == b 2 then ![0,1,2,3] else ![0,1,3,2]

def pattern (n : ℕ) (c : ℕ → ℕ) (t : Row) (π : Fin 4 → Fin 4) : Option Cell → Prop
  | some p => Four n p ∧ (∀ i, node t (π i) = seq p i) ∧
      ∀ i, labels c t (π i) = (![false,false,true,true] : Fin 4 → Bool) i
  | none => let d := labels c t (π 0)
            ∀ i, labels c t (π i) = (![d,d,d,!d] : Fin 4 → Bool) i

def Checked (n : ℕ) (c : ℕ → ℕ) (t : Row) : Prop :=
  (∀ i j, perm c t i = perm c t j → i = j) ∧
    (∀ i, node t i < n) ∧ pattern n c t (perm c t) (balance c t)

instance (n c t) : Decidable (Checked n c t) := by
  unfold Checked
  have dec (p) : Decidable (pattern n c t (perm c t) p) := by
    cases p <;> simp only [pattern,Four,Proper] <;> infer_instance
  letI := dec (balance c t)
  infer_instance

def cost (c : ℕ → ℕ) (t : Row) : ℕ :=
  if (balance c t).isSome then 86 else 258

variable {n : ℕ} {v : ℕ → X} {c : ℕ → ℕ} {ts : Table} {t : Row}

theorem ready (g : Weight) (Z : TileRule.Relation)
    (ok : Checked n c t) (ai : AffineIndependent ℝ (v ∘ node t))
    (lab : TileRule.Labels Z (v ∘ node t) (labels c t))
    (ex : ∀ p, balance c t = some p → Four n p → exchange (data22 g (ordered v p))) :
    ∃ L : HexFilling (LocalSplit.hull (v ∘ node t)) (Fin (cost c t)), Ready g Z L (v ∘ node t) := by
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective (perm c t)
    (Finite.injective_iff_bijective.mp (fun {i j} => ok.1 i j))
  let a := (v ∘ node t) ∘ e
  have hi : AffineIndependent ℝ a := ai.comp_embedding e.toEmbedding
  have h : pattern n c t e (balance c t) := ok.2.2
  rw [← hull_permute _ e]
  suffices ∃ L : HexFilling (LocalSplit.hull a) (Fin (cost c t)),
      TileRule.Fits g L a (labels c t ∘ e) by
    obtain ⟨L,f⟩ := this
    exact ⟨L,labels c t,lab,(fits_permute e).mp f⟩
  unfold cost
  cases b : balance c t with
  | some p =>
    rw [b] at h
    obtain ⟨q,vs,cs⟩ := h
    have va : a = ordered v p := by
      funext i
      change v (node t (e i)) = _
      rw [vs i]
      fin_cases i <;> rfl
    have eq : labels c t ∘ e = ![false,false,true,true] := funext cs
    have ew : exchange (data22 g a) := by rw [va]; exact ex p b q
    obtain ⟨L,sk,_⟩ := LocalSplit.exchange_fill hi _ ew
    rw [eq]
    exact ⟨L,fits22 (by decide) sk⟩
  | none =>
    rw [b] at h
    let d := labels c t (e 0)
    have eq : labels c t ∘ e = ![d,d,d,!d] := funext h
    rw [eq]
    obtain ⟨L,sk,_⟩ := mixed31 hi g (d := d) (b := !d) (by cases d <;> decide)
    exact ⟨L,sk⟩

end PolyHex.Prescribed.Unnumbered.LocalScheme
