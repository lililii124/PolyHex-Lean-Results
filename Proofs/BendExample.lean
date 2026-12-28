import BendContacts

namespace PolyHex.Prescribed.Unnumbered.Bend
open Set Cubical BoundaryQuads
open CubeExample (cube)
noncomputable section

open Warp (w panel num numbered same pair_table nextFace)

theorem inj : Function.Injective v := by
  have z : ∀ a b, src a = src b → a = b := by decide
  exact fun a b h => z a b (inject (e.injective h))

theorem list : PanelList panels v := by
  refine ⟨inj,fun _ => (0,false),?_⟩
  intro t
  rw [listed_panel]
  have eq (p) : panelTuple v (fun _ => (0,false)) p = fun j => v (panelVertex p j) := by
    funext j
    simp [panelTuple,readAt]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨panel f,eq _⟩
  · rintro ⟨p,rfl⟩
    refine ⟨num p,?_⟩
    rw [eq]
    funext j
    unfold quad w
    rw [numbered]

theorem card : panels.card = 10 := bicuboid_card ⟨v,list⟩

theorem rat : RationalSurface panels := by
  intro t h j
  obtain ⟨f,rfl⟩ := (listed_panel _).mp h
  intro i
  exact ⟨(pt (w f j) i : ℚ),by simp [quad,at_v]⟩

theorem same_iff (f j g k) : side (quad g) k = side (quad f) j ↔ same f j g k := by
  have ne : w f j ≠ w f (j+1) := (by decide : ∀ f j, w f j ≠ w f (j+1)) f j
  constructor
  · intro h
    rcases segment_joins (inj.ne ne) h.symm with eq|eq
    · exact Or.inl ⟨inj (congrArg Prod.fst eq),inj (congrArg Prod.snd eq)⟩
    · exact Or.inr ⟨inj (congrArg Prod.fst eq),inj (congrArg Prod.snd eq)⟩
  · unfold side quad
    rintro (⟨a,b⟩|⟨a,b⟩)
    · rw [a,b]
    · rw [a,b,segment_symm]

theorem twice (A) (h : ∃ t ∈ panels, ∃ j, side t j = A) :
    ∃ t ∈ panels, ∃ u ∈ panels, t ≠ u ∧ ∀ z ∈ panels, (∃ j, side z j = A) ↔ z = t ∨ z = u := by
  obtain ⟨t,ht,j,rfl⟩ := h
  obtain ⟨f,rfl⟩ := (listed_panel t).mp ht
  obtain ⟨ne,tab⟩ := pair_table f j
  have allq (g) := (listed_panel _).mpr ⟨g,rfl⟩
  refine ⟨_,allq f,_,allq (nextFace f j),numbered_inj.ne ne,?_⟩
  intro z hz
  obtain ⟨g,rfl⟩ := (listed_panel z).mp hz
  rw [numbered_inj.eq_iff,numbered_inj.eq_iff,← tab]
  exact exists_congr (same_iff f j g)

theorem surface : Surface solid panels := by
  refine ⟨?_,?_,twice,rim⟩
  · intro t ht
    obtain ⟨f,rfl⟩ := (listed_panel t).mp ht
    exact strict f
  intro t ht u hu ne
  obtain ⟨f,rfl⟩ := (listed_panel t).mp ht
  obtain ⟨g,rfl⟩ := (listed_panel u).mp hu
  exact contact f g (fun d => ne (congrArg quad d))

theorem sphere : PL.Sphere panels := by
  have eq : PL.carrier panels = frontier solid := Set.ext fun x => (rim x).symm
  exact ⟨surface.strict,surface.meet,twice,by rw [eq]; exact outer⟩

theorem extension : PL.Extension panels := by
  have eq : PL.carrier panels = frontier solid := Set.ext fun x => (rim x).symm
  exact ⟨e,by rw [eq,solid,e.image_frontier],pieces bottom top cube slab_order slab_ends cover⟩

end
end PolyHex.Prescribed.Unnumbered.Bend
