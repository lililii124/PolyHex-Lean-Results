import PolytopeFaces

namespace PolyHex.Prescribed.Unnumbered.Lift.View
open Set Cubical
variable {Q S T : Set Y}

structure Plane where
  f : Y →L[ℝ] ℝ
  level : ℝ

def Plane.gap (a : Plane) (x : Y) := a.level - a.f x
def Plane.Valid (a : Plane) (Q : Set Y) :=
  (∀ x ∈ Q, 0 ≤ a.gap x) ∧ ∀ x ∈ interior Q, 0 < a.gap x

def Plane.face (a : Plane) (Q : Set Y) := {x | x ∈ Q ∧ a.gap x = 0}

theorem Plane.mix (a : Plane) (x y : Y) (r s : ℝ) (h : r+s=1) :
    a.gap (r • x + s • y) = r*a.gap x + s*a.gap y := by
  simp only [gap,map_add,map_smul,smul_eq_mul]
  rw [show s = 1-r by linarith]
  ring

theorem Plane.cont (a : Plane) : Continuous a.gap :=
  continuous_const.sub a.f.continuous

theorem Plane.proper (q : Poly4 Q) (a : Plane) (v : a.Valid Q) (m : (a.face Q).Nonempty) :
    Proper4 Q (a.face Q) := by
  refine ⟨m,?_,?_,fun _ h => h.1,?_⟩
  · intro e
    obtain ⟨x,h⟩ := q.1
    exact (v.2 x h).ne' (show x ∈ a.face Q from e.symm.subset (interior_subset h)).2
  · intro x hx y hy r s p b t
    exact ⟨q.2.2.1 hx.1 hy.1 p b t,by rw [a.mix _ _ _ _ t,hx.2,hy.2]; ring⟩
  · rintro x hx y hy _ h ⟨r,s,p,b,t,rfl⟩
    have e := h.2
    rw [a.mix _ _ _ _ t] at e
    have l := mul_nonneg p.le (v.1 x hx)
    have u := mul_nonneg b.le (v.1 y hy)
    exact ⟨⟨hx,mul_left_cancel₀ p.ne' (by rw [mul_zero]; linarith only [e,l,u])⟩,
      ⟨hy,mul_left_cancel₀ b.ne' (by rw [mul_zero]; linarith only [e,l,u])⟩⟩

theorem touch (q : Poly4 Q) {x} (h : x ∈ frontier Q) :
    ∃ a : Plane, a.Valid Q ∧ x ∈ a.face Q := by
  obtain ⟨f,p⟩ := geometric_hahn_banach_open_point q.2.2.1.interior isOpen_interior h.2
  refine ⟨⟨f,f x⟩,⟨?_,fun y hy => sub_pos.mpr (p y hy)⟩,q.2.1.isClosed.frontier_subset h,
    sub_self _⟩
  intro y hy
  apply sub_nonneg.mpr
  by_contra! bad
  obtain ⟨o,t⟩ := q.1
  have op : IsOpen {z | f x < f z} := isOpen_lt continuous_const f.continuous
  obtain ⟨z,e,w⟩ := near op (show y ∈ {z | f x < f z} from bad) o
  exact (p z (q.2.2.1.openSegment_self_interior_subset_interior hy t w)).not_le (le_of_lt e)

theorem covered (q : Poly4 Q) {x} (h : x ∈ frontier Q) :
    ∃ S, Facet4 Q S ∧ x ∈ S := by
  obtain ⟨a,v,e⟩ := touch q h
  obtain ⟨S,k,s⟩ := larger q (a.proper q v ⟨x,e⟩)
  exact ⟨S,k,s e⟩

theorem supporting (q : Poly4 Q) (s : Facet4 Q S) :
    ∃ a : Plane, a.Valid Q ∧ S = a.face Q := by
  let D := {T | Proper4 Q T ∧ ∃ a : Plane, a.Valid Q ∧ T = a.face Q}
  have fin : D.Finite := (finite q).subset (fun _ h => h.1)
  letI := fin.fintype
  have u (x) (h : x ∈ S) : ∃ i : D, x ∈ i.val := by
    obtain ⟨a,v,e⟩ := touch q (boundary s.1 h)
    exact ⟨⟨_,a.proper q v ⟨x,e⟩,a,v,rfl⟩,e⟩
  obtain ⟨i,inc⟩ := finite_faces s.1 Subtype.val (fun i : D => i.property.1.2.2.2) u
  obtain ⟨a,v,e⟩ := i.property.2
  exact ⟨a,v,(s.2 i.val i.property.1 inc).trans e⟩

end PolyHex.Prescribed.Unnumbered.Lift.View
