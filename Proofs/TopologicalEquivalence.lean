import TopologicalMesh
import AtlasCost
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

open CubeExample (corner cube corner_mem)
local infixl:65 " ⊕₂ " => Parity.addBit
namespace TopoTable
variable {F q H I : ℕ} {Q : Grid K F q} (T : TopoTable Q H I)
noncomputable section

theorem mem (i u) : (T.tile i).site u ∈ (T.tile i).region :=
  ⟨corner u,corner_mem u,rfl⟩

theorem pre (i j) :
    Convex ℝ (cube ∩ (T.tile i).map ⁻¹' (T.tile j).region) ∧
      IsExtreme ℝ cube (cube ∩ (T.tile i).map ⁻¹' (T.tile j).region) := by
  obtain ⟨S,cv,ex,eq⟩ := T.meet i j
  have same : cube ∩ (T.tile i).map ⁻¹' (T.tile j).region = S := by
    ext x
    constructor
    · rintro ⟨a,b⟩
      have h : (T.tile i).map x ∈ (T.tile i).map '' S :=
        eq.subset ⟨⟨x,a,rfl⟩,b⟩
      obtain ⟨y,hy,e⟩ := h
      exact (T.tile i).inj (ex.1 hy) a e ▸ hy
    · intro h
      exact ⟨ex.1 h,(eq.symm.subset ⟨x,h,rfl⟩).2⟩
  rw [same]
  exact ⟨cv,ex⟩

theorem common (x : X) (hx : x ∈ K) :
    ∃ y, ∀ j, x ∈ (T.tile j).region → y ∈ range (T.tile j).site := by
  obtain ⟨i,hi⟩ := (T.cover x).mp hx
  let S := {z | z ∈ cube ∧ ∀ j, x ∈ (T.tile j).region → (T.tile i).map z ∈ (T.tile j).region}
  have ex : IsExtreme ℝ cube S := by
    refine ⟨fun _ h => h.1,?_⟩
    intro a ha b hb z hz seg
    have mid (j) (hj : x ∈ (T.tile j).region) :=
      (T.pre i j).2.2 ha hb ⟨hz.1,hz.2 j hj⟩ seg
    exact ⟨⟨ha,fun j hj => (mid j hj).1.2⟩,⟨hb,fun j hj => (mid j hj).2.2⟩⟩
  obtain ⟨p,hp,px⟩ := hi
  have ne : S.Nonempty := ⟨p,hp,by rw [px]; exact fun j h => h⟩
  obtain ⟨u,hu⟩ := CubeExample.cell.corner_in ex ne
  exact ⟨_,fun j hj => T.vertices i j _ (mem_range_self u) (hu.2 j hj)⟩

def label (i : Fin H) (x : X) := bit (Function.invFun (T.tile i).site x)

theorem atSite (i u) : T.label i ((T.tile i).site u) = bit u := by
  have inj : Function.Injective (T.tile i).site :=
    fun a b h => CubeExample.corner_injective
      ((T.tile i).inj (corner_mem a) (corner_mem b) h)
  rw [label,Function.leftInverse_invFun inj u]

theorem step (i j u v) (a : (T.tile i).site u ∈ (T.tile j).region)
    (b : (T.tile i).site v ∈ (T.tile j).region) (h : u = v ∨ Adj u v) :
    T.label j ((T.tile i).site u) ⊕₂ T.label j ((T.tile i).site v) = bit u ⊕₂ bit v := by
  rcases h with rfl|h
  · exact (by decide : ∀ a b : Bool, a ⊕₂ a = b ⊕₂ b) _ _
  obtain ⟨p,q,adj,ep,eq,_⟩ := T.edges i j u v h a b
  rw [← ep,← eq,T.atSite,T.atSite,bit_edge _ _ adj,bit_edge _ _ h]

theorem agree (i j u v) (a : (T.tile i).site u ∈ (T.tile j).region)
    (b : (T.tile i).site v ∈ (T.tile j).region) :
    T.label i ((T.tile i).site u) ⊕₂ T.label i ((T.tile i).site v) =
      T.label j ((T.tile i).site u) ⊕₂ T.label j ((T.tile i).site v) := by
  obtain ⟨r,s⟩ := CubeExample.face_walk _ (T.pre i j).1 (T.pre i j).2 u v
    ⟨corner_mem u,a⟩ ⟨corner_mem v,b⟩
  have walk : ∀ u v : Corner, (u = first u v ∨ Adj u (first u v)) ∧
      (first u v = second u v ∨ Adj (first u v) (second u v)) ∧
      (second u v = v ∨ Adj (second u v) v) := by decide
  obtain ⟨l,m,n⟩ := walk u v
  rw [T.atSite,T.atSite]
  exact (by decide : ∀ a b c d e f g h : Bool, a ⊕₂ b = e ⊕₂ f → b ⊕₂ c = f ⊕₂ g →
    c ⊕₂ d = g ⊕₂ h → e ⊕₂ h = a ⊕₂ d) _ _ _ _ _ _ _ _
    (T.step i j _ _ a r.2 l) (T.step i j _ _ r.2 s.2 m) (T.step i j _ _ s.2 b n)

def atlas : Atlas K (Fin H) where
  patch i := (T.tile i).region
  vert i := range (T.tile i).site
  closed i := (CubeExample.domain.compact.image_of_continuousOn (T.tile i).cont).isClosed
  finite _ := finite_range _
  cover := T.cover
  common := T.common
  transfer := T.vertices
  label := T.label
  agree := by
    rintro i j _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ ⟨p,hp⟩ ⟨q,hq⟩
    exact T.agree i j u v (hp ▸ T.mem j p) (hq ▸ T.mem j q)

include T in
theorem parity (d : Domain K) : Conditions Q := by
  apply (Q.translation d.compact.isClosed).mpr
  refine ⟨Necessity.even_faces T.inc,?_⟩
  intro v bound
  obtain ⟨chain,h⟩ := bound
  obtain ⟨δ,pos,f,hs,hc,values⟩ := T.atlas.local_cost d.compact
  obtain ⟨n,hn⟩ := Singular.chain_eventually chain pos hs hc
  have test : Singular.Test (Singular.cost f n) :=
    ⟨fun g => Singular.cost_congr f n g,Singular.cost_rev hs n⟩
  have val (j) : Singular.cost f n (Singular.line (Q.edges j).1 (Q.edges j).2) = true := by
    obtain ⟨⟨i,u,w,adj,a,b,arc⟩,_⟩ := (T.arcs (Q.edges j).1 (Q.edges j).2
      (Q.edge j)).mpr ⟨⟨j,Or.inl rfl⟩,rfl⟩
    have sub : Q.edge j ⊆ (T.tile i).region := by
      rw [← arc]
      exact image_mono (CubeExample.cube_convex.segment_subset (corner_mem u) (corner_mem w))
    change segment ℝ _ _ ⊆ _ at sub
    rw [← a,← b] at sub ⊢
    rw [values i _ _ (mem_range_self u) (mem_range_self w) sub n]
    change T.label i _ ⊕₂ T.label i _ = true
    rw [T.atSite,T.atSite,bit_edge _ _ adj]
  have eq := h _ test
  rw [hn n le_rfl,funext val,Necessity.dot_ones] at eq
  exact eq.symm
end
end TopoTable

theorem topological_to_cycles (d : Domain K) (t : TopologicalFill K B) : Cycles K B := by
  obtain ⟨_,_,Q,h,_,_,⟨T⟩⟩ := t
  exact h.cycles.mpr (Q.conditions_iff_unordered.mp (T.parity d))

theorem topological_to_geometric (d : Domain K) (s : Surface K B)
    (t : TopologicalFill K B) : ∃ C, Mesh K B C :=
  (mesh_iff_cycles d s).mpr (topological_to_cycles d t)

theorem no_topological_counterexample :
    ¬ ∃ K B, Domain K ∧ Surface K B ∧ TopologicalFill K B ∧ ¬ ∃ C, Mesh K B C := by
  rintro ⟨_,_,d,s,t,h⟩
  exact h (topological_to_geometric d s t)
end PolyHex.Prescribed.Unnumbered
