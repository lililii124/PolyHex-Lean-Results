import AlmostCubical

namespace PolyHex.Prescribed.Unnumbered.Lift
open Set Cubical BoundaryQuads

/-- Both levels may vary. Strict separation is only required on the base. -/
structure Band (S : Set X) where
  lo : X → ℝ
  hi : X → ℝ
  lower : Aff lo
  upper : Aff hi
  gap : ∀ x ∈ S, lo x < hi x

namespace Band
noncomputable section
variable {S : Set X} (b c : Band S)

def strip : Set Y := {p | p.1 ∈ S ∧ b.lo p.1 ≤ p.2 ∧ p.2 ≤ b.hi p.1}

def ratio (p : Y) := (p.2 - b.lo p.1) / (b.hi p.1 - b.lo p.1)
def send (p : Y) : Y :=
  (p.1,c.lo p.1 + b.ratio p * (c.hi p.1 - c.lo p.1))

theorem range_ratio {p} (m : p ∈ b.strip) : b.ratio p ∈ Prism.I := by
  have pos := sub_pos.mpr (b.gap _ m.1)
  exact ⟨div_nonneg (sub_nonneg.mpr m.2.1) pos.le,(div_le_one pos).mpr
    (sub_le_sub_right m.2.2 _)⟩

theorem value {p : Y} (s : p.1 ∈ S) (u : ℝ) :
    b.ratio (p.1,b.lo p.1 + u * (b.hi p.1 - b.lo p.1)) = u := by
  have pos := sub_pos.mpr (b.gap _ s)
  simp only [ratio,add_sub_cancel_left,mul_div_cancel_right₀ _ pos.ne']

theorem recover {p} (m : p ∈ b.strip) :
    b.lo p.1 + b.ratio p * (b.hi p.1 - b.lo p.1) = p.2 := by
  have pos := sub_pos.mpr (b.gap _ m.1)
  rw [ratio,div_mul_cancel₀ _ pos.ne',add_sub_cancel]

theorem transport {p} (m : p ∈ b.strip) : b.send c p ∈ c.strip := by
  have pos := sub_pos.mpr (c.gap _ m.1)
  have h := b.range_ratio m
  refine ⟨m.1,le_add_of_nonneg_right (mul_nonneg h.1 pos.le),?_⟩
  change c.lo p.1 + b.ratio p * (c.hi p.1 - c.lo p.1) ≤ c.hi p.1
  linarith only [mul_le_of_le_one_left pos.le h.2]

theorem inverse {p} (m : p ∈ b.strip) : c.send b (b.send c p) = p := by
  refine Prod.ext rfl ?_
  change b.lo p.1 + c.ratio (b.send c p) * (b.hi p.1 - b.lo p.1) = p.2
  rw [show c.ratio (b.send c p) = b.ratio p from c.value (p := p) m.1 _,b.recover m]

theorem on_lower {p} (m : p ∈ b.strip) :
    (b.send c p).2 = c.lo (b.send c p).1 ↔ p.2 = b.lo p.1 := by
  constructor
  · intro e
    have inv := congrArg Prod.snd (b.inverse c m)
    change b.lo p.1 + c.ratio (b.send c p) * (b.hi p.1 - b.lo p.1) = p.2 at inv
    simpa only [ratio,e,sub_self,zero_div,zero_mul,add_zero] using inv.symm
  · intro e
    change c.lo p.1 + b.ratio p * (c.hi p.1 - c.lo p.1) = c.lo p.1
    rw [ratio,e,sub_self,zero_div,zero_mul,add_zero]

theorem on_upper {p} (m : p ∈ b.strip) :
    (b.send c p).2 = c.hi (b.send c p).1 ↔ p.2 = b.hi p.1 := by
  have tip (d f : Band S) {q} (h : q ∈ d.strip) (e : q.2 = d.hi q.1) :
      (d.send f q).2 = f.hi (d.send f q).1 := by
    have pos := sub_pos.mpr (d.gap _ h.1)
    change f.lo q.1 + d.ratio q * (f.hi q.1 - f.lo q.1) = f.hi q.1
    rw [ratio,e,div_self pos.ne',one_mul,add_sub_cancel]
  refine ⟨fun e => ?_,tip b c m⟩
  have h := tip c b (b.transport c m) e
  rwa [b.inverse c m] at h

/-- A face containing an interior point of a vertical fibre contains the entire fibre. -/
theorem saturated (D : Poset4 b.strip) {p q : Y} (m : p ∈ b.strip) (n : q ∈ b.strip)
    (x : p.1 = q.1) (l : p.2 = b.lo p.1 → q.2 = b.lo q.1)
    (u : p.2 = b.hi p.1 → q.2 = b.hi q.1) (h : p ∈ D.val) : q ∈ D.val := by
  rcases m.2.1.eq_or_lt with e|lo
  · have eq := Prod.ext x (e.symm.trans ((congrArg b.lo x).trans (l e.symm).symm))
    exact eq ▸ h
  rcases m.2.2.eq_or_lt with e|hi
  · have eq := Prod.ext x (e.trans ((congrArg b.hi x).trans (u e).symm))
    exact eq ▸ h
  have pos := b.gap _ m.1
  let L : Y := (p.1,b.lo p.1)
  let U : Y := (p.1,b.hi p.1)
  have pl : L ∈ b.strip := ⟨m.1,le_rfl,pos.le⟩
  have pu : U ∈ b.strip := ⟨m.1,pos.le,le_rfl⟩
  have mem : p.2 ∈ openSegment ℝ (b.lo p.1) (b.hi p.1) := by
    rw [openSegment_eq_Ioo pos]
    exact ⟨lo,hi⟩
  obtain ⟨a,t,ha,ht,sum,eq⟩ := mem
  have e := D.property.2.2 pl pu h
    ⟨a,t,ha,ht,sum,Prod.ext (show a • p.1 + t • p.1 = p.1 by rw [← add_smul,sum,one_smul]) eq⟩
  apply D.property.1.segment_subset e.1 e.2
  have mq : q.2 ∈ segment ℝ (b.lo p.1) (b.hi p.1) := by
    rw [segment_eq_Icc pos.le,x]
    exact n.2
  obtain ⟨i,j,pi,pj,s,f⟩ := mq
  exact ⟨i,j,pi,pj,s,Prod.ext (show i • p.1 + j • p.1 = q.1 by rw [← add_smul,s,one_smul,x]) f⟩

end
end Band
end PolyHex.Prescribed.Unnumbered.Lift
