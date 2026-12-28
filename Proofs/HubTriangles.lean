import DoubleHub

namespace PolyHex.Prescribed.Unnumbered.Lift.Across
open Set Cubical BoundaryQuads HexSupport CubeExample
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {A D U V : ↥C}

theorem unique_miss (s : Surface K B) (m : Mesh K B C)
    (d : Neighbors A D) (u : Neighbors A U) (v : Neighbors A V)
    (du : D ≠ U) (dv : D ≠ V) (n : ¬ Triple A D U) (t : ¬ Triple A D V) : U = V := by
  obtain ⟨p,⟨P⟩,face⟩ := facets m A
  obtain ⟨f,a⟩ := face D d
  obtain ⟨g,b⟩ := face U u
  obtain ⟨h,c⟩ := face V v
  have fg : f ≠ g := by rintro rfl; exact du (different s m d u (a.symm.trans b))
  have fh : f ≠ h := by rintro rfl; exact dv (different s m d v (a.symm.trans c))
  have x := not_ne_iff.mp (mt (hit_axis P a b fg).mpr n)
  have y := not_ne_iff.mp (mt (hit_axis P a c fh).mpr t)
  have e := Incidences.single_opposite _ _ _ x y fg fh
  subst h
  exact different s m u v (b.symm.trans c)

theorem three_hits (s : Surface K B) (m : Mesh K B C)
    (d : Neighbors A D) (u : Neighbors A U) (v : Neighbors A V)
    (du : D ≠ U) (dv : D ≠ V) (uv : U ≠ V)
    (r : Triple A D U) (t : Triple A D V) (k : Triple A U V) :
    Triple D U V := by
  obtain ⟨p,⟨P⟩,face⟩ := facets m A
  obtain ⟨f,a⟩ := face D d
  obtain ⟨g,b⟩ := face U u
  obtain ⟨h,c⟩ := face V v
  have fg : f ≠ g := by rintro rfl; exact du (different s m d u (a.symm.trans b))
  have fh : f ≠ h := by rintro rfl; exact dv (different s m d v (a.symm.trans c))
  have gh : g ≠ h := by rintro rfl; exact uv (different s m u v (b.symm.trans c))
  obtain ⟨w,i,j,l⟩ := Incidences.three_axes f g h ((hit_axis P a b fg).mp r)
    ((hit_axis P a c fh).mp t) ((hit_axis P b c gh).mp k)
  exact ⟨_,(a.subset ((P.side_iff _ w).mpr i)).2,
    (b.subset ((P.side_iff _ w).mpr j)).2,(c.subset ((P.side_iff _ w).mpr l)).2⟩

theorem four_touch (s : Surface K B) (m : Mesh K B C)
    (ad : Neighbors A D) (au : Neighbors A U) (av : Neighbors A V)
    (du : Neighbors D U) (dv : Neighbors D V) (uv : Neighbors U V) :
    Triple A D U := by
  by_contra n
  have a : Triple V A D := by
    by_contra e
    apply distinct uv
    apply unique_miss s m ad au av (distinct du) (distinct dv) n
    rintro ⟨x,h,k,l⟩
    exact e ⟨x,l,h,k⟩
  have b : Triple V A U := by
    by_contra e
    apply distinct dv
    apply unique_miss s m au ad av (distinct du).symm (distinct uv)
    · rintro ⟨x,h,k,l⟩
      exact n ⟨x,h,l,k⟩
    rintro ⟨x,h,k,l⟩
    exact e ⟨x,l,h,k⟩
  have c : Triple V D U := by
    by_contra e
    apply distinct av
    apply unique_miss s m du (other m ad) dv (distinct au).symm (distinct uv)
    · rintro ⟨x,h,k,l⟩
      exact n ⟨x,l,h,k⟩
    rintro ⟨x,h,k,l⟩
    exact e ⟨x,l,h,k⟩
  exact n (three_hits s m (other m av) (other m dv) (other m uv)
    (distinct ad) (distinct au) (distinct du) a b c)

theorem DoubleHub.cross (s : Surface K B) (m : Mesh K B C) (h : DoubleHub A D)
    (a : U ≠ A) (d : U ≠ D) : Triple A D U := by
  obtain ⟨V,i,j,k⟩ := h.around U a d
  exact four_touch s m (h.left D h.ne) (h.left U a.symm) (h.left V i.symm)
    (h.right U d.symm) (h.right V j.symm) k

end PolyHex.Prescribed.Unnumbered.Lift.Across
