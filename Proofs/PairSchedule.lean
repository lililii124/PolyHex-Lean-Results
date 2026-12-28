import FaceMatching
import SphereCycles
namespace PolyHex.Prescribed.Unnumbered
open Cubical
variable {K : Set X} {F q : ℕ}
namespace Pairing

/-- Number each matched pair once, with one retained and one terminal base. -/
theorem numbering {m : Fin F → Fin F} (inv : ∀ i, m (m i) = i) (ne : ∀ i, i ≠ m i) :
    ∃ π : (Fin (F/2) × Bool) ≃ Fin F, ∀ p, π (p,true) = m (π (p,false)) := by
  let S := {i : Fin F // i < m i}
  let g : S × Bool → Fin F := fun p => if p.2 then m p.1.val else p.1.val
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      have u := i.property
      have v := j.property
      cases a <;> cases b <;> simp only [g,Bool.false_eq_true,if_false,if_true] at h
      · exact Prod.ext (Subtype.ext h) rfl
      · rw [h,inv] at u
        exact (lt_asymm u v).elim
      · rw [← h,inv] at v
        exact (lt_asymm v u).elim
      · exact Prod.ext (Subtype.ext ((Function.LeftInverse.injective inv) h)) rfl
    · intro i
      rcases lt_or_gt_of_ne (ne i) with h|h
      · exact ⟨(⟨i,h⟩,false),rfl⟩
      · have k : m i < m (m i) := by rw [inv];exact h
        exact ⟨(⟨m i,k⟩,true),inv i⟩
  let b := Equiv.ofBijective g bij
  have size : Fintype.card S = F/2 := by
    have e := Fintype.card_congr b
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at e
    omega
  let e := (Fintype.equivFinOfCardEq size).symm
  exact ⟨(Equiv.prodCongr e (Equiv.refl Bool)).trans b,fun _ => rfl⟩

variable (Q : Grid K F q)

def corner (i : Fin F) (r : Reading) (k : Fin 4) := (Q.quad i).v (readAt r k)

theorem read_edge (i k) (x y : X) (h : TriangleSystem.Joins (Q.edges (Q.face_edge i k)) x y) :
    ∃ r, corner Q i r 0 = x ∧ corner Q i r 1 = y := by
  have dir : ((Q.quad i).v k = x ∧ (Q.quad i).v (k+1) = y) ∨
      ((Q.quad i).v k = y ∧ (Q.quad i).v (k+1) = x) := by
    rcases Q.ends i k with a|a <;> rcases h with b|b <;>
      have e := a.symm.trans b <;> simp only [Prod.mk.injEq] at e <;>
      first | exact .inl e | exact .inr e | exact .inl e.symm | exact .inr e.symm
  rcases dir with d|d
  · exact ⟨(k,false),by simpa [corner,readAt] using d⟩
  · exact ⟨(k+1,true),by simpa [corner,readAt] using d.symm⟩

def Alternates (c : X → Bool) (i : Fin F) (r : Reading) : Prop :=
  ∀ k : Fin 4, c (corner Q i r k) = decide (k.val % 2 = 1)

theorem alternates {c : X → Bool} (h : ∀ j, c (Q.edges j).1 ≠ c (Q.edges j).2)
    (i : Fin F) (r : Reading) (black : c (corner Q i r 0) = false) :
    Alternates Q c i r := by
  have edge (k : Fin 4) : c ((Q.quad i).v k) ≠ c ((Q.quad i).v (k+1)) := by
    have p := h (Q.face_edge i k)
    rcases Q.ends i k with a|a <;> rw [a] at p
    · exact p
    · exact Ne.symm p
  have move (k : Fin 4) : c (corner Q i r k) ≠ c (corner Q i r (k+1)) := by
    have adj := (by decide : ∀ a : Reading, ∀ j : Fin 4,
      readAt a (j+1) = readAt a j + 1 ∨ readAt a j = readAt a (j+1) + 1) r k
    unfold corner
    rcases adj with a|a
    · rw [a]; exact edge _
    · rw [a]; exact Ne.symm (edge _)
  have next := (by decide : ∀ a b c d : Bool, a = false → a ≠ b → b ≠ c → c ≠ d →
    b = true ∧ c = false ∧ d = true) _ _ _ _ black (move 0) (move 1) (move 2)
  intro k
  fin_cases k
  · exact black
  · exact next.1
  · exact next.2.1
  · exact next.2.2

structure Schedule where
  number : (Fin (F/2) × Bool) ≃ Fin F
  edge : Fin (F/2) → Fin q
  color : X → Bool
  reading : Fin (F/2) × Bool → Reading
  label : ∀ p, Alternates Q color (number p) (reading p)
  join : ∀ i b, TriangleSystem.Joins (Q.edges (edge i))
    (corner Q (number (i,b)) (reading (i,b)) 0) (corner Q (number (i,b)) (reading (i,b)) 1)
  fixed : ∀ i k, k < (2:Fin 4) →
    corner Q (number (i,false)) (reading (i,false)) k =
    corner Q (number (i,true)) (reading (i,true)) k

theorem schedule (d : Domain K) (ker : HasKernel K) (ev : F % 2 = 0) :
    Nonempty (Schedule Q) := by
  obtain ⟨φ⟩ := Radial.kernel_sphere d ker
  obtain ⟨m,h⟩ := sphere_pairs Q φ ev
  obtain ⟨π,t⟩ := numbering (fun i => (h i).1) (fun i => (h i).2.1)
  obtain ⟨c,hc⟩ := sphere_exact d Q φ (fun _ => true) (fun _ => rfl)
  have col (j) : c (Q.edges j).1 ≠ c (Q.edges j).2 :=
    (by decide : ∀ a b : Bool, Parity.addBit a b = true → a ≠ b) _ _ (hc j)
  have selected (i) : ∃ e, ∀ b, ∃ k, Q.face_edge (π (i,b)) k = e := by
    obtain ⟨a,b,s⟩ := (h (π (i,false))).2.2
    refine ⟨Q.face_edge (π (i,false)) a,?_⟩
    intro j
    cases j
    · exact ⟨a,rfl⟩
    · exact ⟨b,by rw [t]; exact s.symm⟩
  choose e hi using selected
  have directed (i) : ∃ x y, TriangleSystem.Joins (Q.edges (e i)) x y ∧ c x = false := by
    have nz := col (e i)
    cases p : c (Q.edges (e i)).1
    · exact ⟨_,_,Or.inl (Prod.eta _).symm,p⟩
    · have k : c (Q.edges (e i)).2 = false :=
        (by decide : ∀ a b : Bool, a ≠ b → a = true → b = false) _ _ nz p
      exact ⟨_,_,Or.inr (Prod.eta _).symm,k⟩
  choose x y joined black using directed
  have point (p : Fin (F/2) × Bool) : ∃ r,
      corner Q (π p) r 0 = x p.1 ∧ corner Q (π p) r 1 = y p.1 := by
    obtain ⟨k,f⟩ := hi p.1 p.2
    exact read_edge Q _ k _ _ (by rw [f];exact joined _)
  choose r first second using point
  refine ⟨⟨π,e,c,r,fun p => alternates Q col _ _ (by rw [first];exact black _),?_,?_⟩⟩
  · intro i b
    rw [first,second]
    exact joined _
  · intro i k small
    have p := (by decide : ∀ j : Fin 4, j < 2 → j = 0 ∨ j = 1) k small
    rcases p with rfl|rfl
    · rw [first,first]
    · rw [second,second]

end Pairing
end PolyHex.Prescribed.Unnumbered
