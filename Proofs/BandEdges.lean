import BandRegion
import BendContact
import BandConnections

namespace PolyHex.Prescribed.Unnumbered.Pairing.Plan
open Set Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {p : Plan Q} (D : p.Charts)
variable {a c : BandId F} {x : X}

/-- Distinct bands of one coarse piece can meet only on an interior plate. -/
theorem sibling (d : Domain K) (eq : home a = home c) (ne : a ≠ c)
    (ha : x ∈ (line D a).body) (hc : x ∈ (line D c).body) :
    x ∈ interior (p.block (home a)) ∧
    ∃ b s, x ∈ (line D a).cap b ∧ (line D a).cap b = (line D c).cap s := by
  obtain ⟨i,b,(_|j)⟩ := a
  · exact (ne ((footprint_link i b c).mp eq.symm).symm).elim
  obtain ⟨k,rfl⟩ := (footprint_owner i b c).mp eq.symm
  have diff : j ≠ k := fun e => ne (by subst k;rfl)
  change x ∈ interior (p.block (owner i b)) ∧ _
  rw [← ramp_eq D d]
  exact bend_overlap (ramp_pos D i b) diff ha hc

def Outer (a : BandId F) (x : X) :=
  ∃ b f, x ∈ (line D a).cap b ∧ (line D a).cap b = (Q.quad f).body

def Joint (a c : BandId F) (x : X) :=
  ∃ b s, x ∈ (line D a).cap b ∧ (line D a).cap b = (line D c).cap s

theorem Joint.flip {D : p.Charts} (h : Joint D a c x) : Joint D c a x := by
  obtain ⟨b,s,m,eq⟩ := h
  exact ⟨s,b,eq.subset m,eq.symm⟩

theorem endpoint (d : Domain K) (ha : x ∈ (line D a).body)
    (skin : x ∈ frontier (p.block (home a))) :
    Outer D a x ∨ ∃ b c s, x ∈ (line D a).cap b ∧ Connection D a b c s := by
  rcases a with ⟨i,b,(_|j)⟩
  · change x ∈ frontier (p.block (channel i b)) at skin
    rw [← path_eq D d] at skin
    rcases (straight_trace (path_pos D i b)).subset ⟨ha,skin⟩ with l|r
    · cases b
      · exact Or.inr ⟨false,_,_,l,connection_left D d i⟩
      · exact Or.inr ⟨false,_,_,l,(connection_mid D d i).swap⟩
    · cases b
      · exact Or.inr ⟨true,_,_,r,connection_mid D d i⟩
      · exact Or.inr ⟨true,_,_,r,connection_right D d i⟩
  · change x ∈ frontier (p.block (owner i b)) at skin
    rw [← ramp_eq D d] at skin
    have h := (bend_trace (ramp_pos D i b) j).subset (show x ∈ _ from ⟨ha,skin⟩)
    by_cases z : j = 0
    · subst j
      rw [if_pos rfl] at h
      exact Or.inl ⟨false,_,h,base_eq D i b⟩
    rw [if_neg z] at h
    by_cases k : j = 3
    · subst j
      rw [if_pos rfl] at h
      cases b
      · exact Or.inr ⟨true,_,_,h,(connection_left D d i).swap⟩
      · exact Or.inr ⟨true,_,_,h,(connection_right D d i).swap⟩
    rw [if_neg k] at h
    exact h.elim

theorem cross (d : Domain K) (ne : home a ≠ home c)
    (ha : x ∈ (line D a).body) (hc : x ∈ (line D c).body) :
    Outer D a x ∨ Joint D a c x := by
  have u := line_inside D d a ha
  have v := line_inside D d c hc
  have skin : x ∈ frontier (p.block (home a)) :=
    ⟨subset_closure u,fun hi => ne (p.block_private d hi v)⟩
  rcases endpoint D d ha skin with o|⟨b,k,s,m,e⟩
  · exact Or.inl o
  have eq := (e.2.2 x m _ v).resolve_left ne
  have hit := (line D k).cap_sub s (e.1.subset m)
  by_cases same : k = c
  · subst k
    exact Or.inr ⟨b,s,m,e.1⟩
  have inside := (sibling D d eq same hit hc).1
  exact (e.2.1 (p.block_private d inside u).symm).elim

theorem contacts (d : Domain K) (a c : BandId F) (ne : a ≠ c) :
    (line D a).Contact (line D c) := by
  rintro x ⟨ha,hc⟩
  have joint : Joint D a c x ∨ (Outer D a x ∧ Outer D c x) := by
    by_cases h : home a = home c
    · exact Or.inl (sibling D d h ne ha hc).2
    rcases cross D d h ha hc with f|m
    · rcases cross D d (Ne.symm h) hc ha with g|n
      · exact Or.inr ⟨f,g⟩
      · exact Or.inl n.flip
    · exact Or.inl m
  rcases joint with ⟨b,s,r,e⟩|⟨⟨b,f,r,l⟩,⟨s,g,t,h⟩⟩
  · refine ⟨b,s,⟨r,e.subset r⟩,?_⟩
    rw [e,inter_self]
    exact ⟨IsExtreme.refl ℝ _,IsExtreme.refl ℝ _⟩
  · refine ⟨b,s,⟨r,t⟩,?_⟩
    rw [l,h]
    exact ⟨Q.meet f g,Q.meet g f⟩

end PolyHex.Prescribed.Unnumbered.Pairing.Plan
