import CornerNeighbors

namespace PolyHex.Prescribed.Unnumbered.PL.Neighborhood
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {p : X}

theorem three_planes (h : TrivalentAt B p) (L : X →ₗ[ℝ] ℝ)
    {x y z : X} (a : x ∈ adjacent B p) (b : y ∈ adjacent B p) (c : z ∈ adjacent B p)
    (diff : x ≠ y) (u : L x = L p) (v : L y = L p) (w : L p < L z) :
    ∀ t ∈ adjacent B p, L p ≤ L t := by
  classical
  intro t m
  by_contra! f
  have tx : t ≠ x := fun e => f.ne ((congrArg L e).trans u)
  have ty : t ≠ y := fun e => f.ne ((congrArg L e).trans v)
  have tz : t ≠ z := fun e => (lt_trans f w).ne (congrArg L e)
  have xz : x ≠ z := fun e => w.ne (u.symm.trans (congrArg L e))
  have yz : y ≠ z := fun e => w.ne (v.symm.trans (congrArg L e))
  let S : Finset X := {t,x,y,z}
  have size : S.card = 4 := by simp [S,tx,ty,tz,diff,xz,yz]
  have sub : (↑S : Set X) ⊆ adjacent B p := by
    intro i hi
    simp only [S,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption
  have e := (ncard_le_ncard sub h.1).trans h.2
  rw [ncard_coe_Finset,size] at e
  omega

def FlatFan (B : Finset Tuple) (p : X) :=
  ∃ L : X →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∀ y ∈ adjacent B p, L y = L p

theorem FlatFan.cone (flat : FlatFan B p) (hp : ListedPoint B p) (s : Surface K B) :
    CornerCone B p := by
  obtain ⟨L,nz,h⟩ := flat
  obtain ⟨v,_,ne⟩ := FacetGeometry.off_plane isOpen_univ univ_nonempty nz 0
  have pos : ∃ w, 0 < L w := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact ⟨-(v-0),by rw [map_neg]; exact neg_pos.mpr e⟩
    exact ⟨_,e⟩
  obtain ⟨w,t⟩ := pos
  refine ⟨{L},finite_singleton _,⟨w,by simpa using t⟩,?_⟩
  intro u b m
  have l := neighbors_half hp s L (fun y a => (h y a).ge) b m
  have r := neighbors_half hp s (-L) (fun y a => neg_le_neg (h y a).le) b m
  exact ⟨⟨L,rfl,fun i => le_antisymm (neg_le_neg_iff.mp (r i)) (l i)⟩,by simpa using l⟩

theorem orient_faces (tri : TrivalentAt B p) (hp : ListedPoint B p) (s : Surface K B)
    (skew : ¬ FlatFan B p) (v : Tuple) (b : v ∈ B) (m : p ∈ body v) :
    ∃ L : X →ₗ[ℝ] ℝ, (∀ i, L (v i) = L p) ∧
      (∀ y ∈ adjacent B p, L p ≤ L y) ∧ ∃ y ∈ adjacent B p, L p < L y := by
  obtain ⟨g,rfl⟩ := (s.strict _ b).exists_quad
  obtain ⟨j,rfl⟩ := hp.corner s b m
  obtain ⟨L,nz,h⟩ := g.plane m
  have r (i) := h (g.v i) (g.corners i).1
  have off : ¬ ∀ y ∈ adjacent B (g.v j), L y = L (g.v j) := fun e => skew ⟨L,nz,e⟩
  push_neg at off
  obtain ⟨y,a,c⟩ := off
  obtain ⟨u,v⟩ := neighbors b j
  have d : g.v (j+1) ≠ g.v (j+3) := g.inj.ne (by fin_cases j <;> decide)
  rcases lt_or_gt_of_ne c with e|e
  · exact ⟨-L,fun i => congrArg Neg.neg (r i),three_planes tri (-L) u v a d
      (congrArg Neg.neg (r _)) (congrArg Neg.neg (r _)) (neg_lt_neg e),y,a,neg_lt_neg e⟩
  exact ⟨L,r,three_planes tri L u v a d (r _) (r _) e,y,a,e⟩

end PolyHex.Prescribed.Unnumbered.PL.Neighborhood
