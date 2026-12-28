import OddBlocks
namespace PolyHex.Prescribed.Unnumbered.Links
open Finset
variable {E T : Type}

/-- Nodes are zero edges. Each terminal tetrahedron joins its two opposite edges. -/
def Connected (ends : T → Bool → E) : Prop :=
  ∀ S : Finset E, S.Nonempty → (∃ e, e ∉ S) →
    ∃ t b, ends t b ∈ S ∧ ends t (!b) ∉ S

def Circuit (ends : T → Bool → E) : Prop :=
  ∃ (v : Fin 4 → E) (c : Fin 4 → T), Function.Injective v ∧ Function.Injective c ∧
    ∀ i, ∃ b, ends (c i) b = v i ∧ ends (c i) (!b) = v (i+1)

def Assigned (ends : T → Bool → E) (S : Finset E) (f : E → T) : Prop :=
  Set.InjOn f S ∧ ∀ e ∈ S, ∃ b, ends (f e) b = e ∧ ends (f e) (!b) ∈ S

variable {ends : T → Bool → E}

theorem initial (c : Circuit ends) :
    ∃ S, S.Nonempty ∧ ∃ f, Assigned ends S f := by
  classical
  obtain ⟨v,t,iv,it,h⟩ := c
  let f := Function.extend v t (fun _ => t 0)
  have val (i) : f (v i) = t i := iv.extend_apply _ _ _
  refine ⟨univ.image v,⟨_,mem_image_of_mem v (mem_univ 0)⟩,f,?_,?_⟩
  · intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [val,val] at eq
    exact congrArg v (it eq)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,u,w⟩ := h i
    rw [val]
    exact ⟨b,u,w.symm ▸ mem_image_of_mem v (mem_univ (i+1))⟩

theorem Assigned.enlarge [DecidableEq E] {S f} (a : Assigned ends S f)
    {t b} (hin : ends t b ∈ S) (out : ends t (!b) ∉ S) :
    ∃ g, Assigned ends (insert (ends t (!b)) S) g := by
  let x := ends t (!b)
  have old (e) (he : e ∈ S) : f e ≠ t := by
    intro eq
    obtain ⟨u,h,k⟩ := a.2 e he
    rw [eq] at h k
    have used : ends t u ∈ S := h.symm ▸ he
    rcases (by decide : ∀ u b : Bool, (!b) = u ∨ (!b) = (!u)) u b with eq'|eq' <;>
      rw [eq'] at out
    · exact out used
    · exact out k
  let g (e) := if e = x then t else f e
  have val : g x = t := if_pos rfl
  have prev (e) (he : e ∈ S) : g e = f e :=
    if_neg (fun eq : e = x => out (show x ∈ S from eq ▸ he))
  refine ⟨g,?_,?_⟩
  · intro u hu v hv eq
    rcases mem_insert.mp hu with h|i <;> rcases mem_insert.mp hv with k|j
    · exact h.trans k.symm
    · exact (old v j (((prev _ j).symm.trans eq.symm).trans ((congrArg g h).trans val))).elim
    · exact (old u i (((prev _ i).symm.trans eq).trans ((congrArg g k).trans val))).elim
    · exact a.1 i j (((prev _ i).symm.trans eq).trans (prev _ j))
  · intro e he
    rcases mem_insert.mp he with eq|i
    · subst e
      refine ⟨!b,?_,?_⟩
      · rw [show g (ends t (!b)) = t from val]
      · rw [show g (ends t (!b)) = t from val,Bool.not_not]
        exact mem_insert_of_mem hin
    · obtain ⟨u,h,k⟩ := a.2 e i
      rw [prev _ i]
      exact ⟨_,h,mem_insert_of_mem k⟩

/-- Choose one distinct omitted equation at each zero edge.
The conclusion does not need an orientation convention on the tetrahedra. -/
theorem omit_one [Fintype E] (conn : Connected ends) (c : Circuit ends) :
    ∃ f : E → T, Function.Injective f ∧ ∀ e, ∃ b, ends (f e) b = e := by
  classical
  let P := (univ : Finset E).powerset.filter fun S => S.Nonempty ∧ ∃ f, Assigned ends S f
  obtain ⟨S,h⟩ := initial c
  have good : P.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩⟩
  obtain ⟨A,m,top⟩ := exists_max_image P card good
  obtain ⟨ne,f,a⟩ := (mem_filter.mp m).2
  have full (e) : e ∈ A := by
    by_contra miss
    obtain ⟨t,b,i,j⟩ := conn A ne ⟨e,miss⟩
    have bigger := a.enlarge i j
    have le := top _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),insert_nonempty _ _,bigger⟩)
    rw [card_insert_of_not_mem j] at le
    exact (Nat.not_succ_le_self _ le)
  refine ⟨f,fun x y => a.1 (full x) (full y),fun e => ?_⟩
  obtain ⟨b,p,_⟩ := a.2 e (full e)
  exact ⟨b,p⟩

end PolyHex.Prescribed.Unnumbered.Links
