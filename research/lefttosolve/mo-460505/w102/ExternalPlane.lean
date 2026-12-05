import HullPlane

/-! Counts external planes meeting three noncoplanar directions, by choosing the
unique intersection point on each. All geometric predicates are the registered ones. -/

namespace OMA.S_mo_460505.Projection

open PlaneIntersection

variable {S : Type} {L : Set (Set S)}

def DirectionPoint (c : S) (A : Set S) := {x : S // x ∈ A ∧ x ≠ c}

def External (L : Set (Set S)) (c : S) (A B D : Set S) :=
  {P : Set S // IsPlane L P ∧ c ∉ P ∧
    (P ∩ A).Nonempty ∧ (P ∩ B).Nonempty ∧ (P ∩ D).Nonempty}

structure Frame (L : Set (Set S)) (c : S) (A B D : Set S) : Prop where
  lineA : A ∈ L
  lineB : B ∈ L
  lineD : D ∈ L
  rootA : c ∈ A
  rootB : c ∈ B
  rootD : c ∈ D
  neAB : A ≠ B
  neAD : A ≠ D
  neBD : B ≠ D
  noPlane : ∀ P, IsPlane L P → A ⊆ P → B ⊆ P → D ⊆ P → False

private theorem same_line (hL : IsLinearSpace L) {c x : S} (hne : x ≠ c)
    {A B : Set S} (ha : A ∈ L) (hb : B ∈ L)
    (hca : c ∈ A) (hcb : c ∈ B) (hxa : x ∈ A) (hxb : x ∈ B) : A = B :=
  (hL.2 x c hne).unique ⟨ha, hxa, hca⟩ ⟨hb, hxb, hcb⟩

private theorem distinct_points (hL : IsLinearSpace L) {c : S} {A B : Set S}
    (ha : A ∈ L) (hb : B ∈ L) (hca : c ∈ A) (hcb : c ∈ B) (hab : A ≠ B)
    (x : DirectionPoint c A) (y : DirectionPoint c B) : x.val ≠ y.val := by
  intro h
  exact hab (same_line hL x.property.2 ha hb hca hcb x.property.1 (h ▸ y.property.1))

private theorem generators_mem {x y z : S} :
    x ∈ hull L {x,y,z} ∧ y ∈ hull L {x,y,z} ∧ z ∈ hull L {x,y,z} := by
  have hs : ({x,y,z} : Set S) ⊆ hull L {x,y,z} :=
    fun _ ha => Set.mem_sInter.mpr (fun _ h => h.1 ha)
  exact ⟨hs (by simp), hs (by simp), hs (by simp)⟩

private theorem line_in_plane {c : S} {A P : Set S} (hp : IsPlane L P) (ha : A ∈ L)
    (hc : c ∈ P) (hr : c ∈ A) (x : DirectionPoint c A) (hx : x.val ∈ P) : A ⊆ P :=
  plane_isClosed hp A ha x.val hx c hc x.property.2 x.property.1 hr

variable {c : S} {A B D : Set S}

theorem transverse_triple (hL : IsLinearSpace L) (f : Frame L c A B D)
    (x : DirectionPoint c A) (y : DirectionPoint c B) (z : DirectionPoint c D) :
    ¬ Collinear L {x.val,y.val,z.val} := by
  have hxy := distinct_points hL f.lineA f.lineB f.rootA f.rootB f.neAB x y
  have hn : ¬ Collinear L {c,x.val,y.val} := by
    rintro ⟨m, hm, hs⟩
    have hcm := hs (show c ∈ ({c,x.val,y.val} : Set S) by simp)
    have hxm := hs (show x.val ∈ ({c,x.val,y.val} : Set S) by simp)
    have hym := hs (show y.val ∈ ({c,x.val,y.val} : Set S) by simp)
    exact f.neAB ((same_line hL x.property.2 f.lineA hm f.rootA hcm x.property.1 hxm).trans
      (same_line hL y.property.2 hm f.lineB hcm f.rootB hym y.property.1))
  let P := hull L {c,x.val,y.val}
  have hp : IsPlane L P := ⟨c, x.val, y.val, Ne.symm x.property.2, Ne.symm y.property.2,
    hxy, hn, rfl⟩
  obtain ⟨hc, hx, hy⟩ := generators_mem (L := L) (x := c) (y := x.val) (z := y.val)
  rintro ⟨m, hm, hs⟩
  have hmP : m ⊆ P := plane_isClosed hp m hm _ hx _ hy hxy (hs (by simp)) (hs (by simp))
  have hz : z.val ∈ P := hmP (hs (by simp))
  exact f.noPlane P hp (line_in_plane hp f.lineA hc f.rootA x hx)
    (line_in_plane hp f.lineB hc f.rootB y hy) (line_in_plane hp f.lineD hc f.rootD z hz)

private def planeOf (hL : IsLinearSpace L) (f : Frame L c A B D)
    (t : DirectionPoint c A × DirectionPoint c B × DirectionPoint c D) :
    External L c A B D := ⟨hull L {t.1.val,t.2.1.val,t.2.2.val}, by
  obtain ⟨x,y,z⟩ := t
  let P := hull L {x.val,y.val,z.val}
  have hp : IsPlane L P := ⟨x.val, y.val, z.val,
    distinct_points hL f.lineA f.lineB f.rootA f.rootB f.neAB x y,
    distinct_points hL f.lineA f.lineD f.rootA f.rootD f.neAD x z,
    distinct_points hL f.lineB f.lineD f.rootB f.rootD f.neBD y z,
    transverse_triple hL f x y z, rfl⟩
  obtain ⟨hx,hy,hz⟩ := generators_mem (L := L) (x := x.val) (y := y.val) (z := z.val)
  have hc : c ∉ P := fun hc => f.noPlane P hp (line_in_plane hp f.lineA hc f.rootA x hx)
    (line_in_plane hp f.lineB hc f.rootB y hy) (line_in_plane hp f.lineD hc f.rootD z hz)
  exact ⟨hp, hc, ⟨_,hx,x.property.1⟩, ⟨_,hy,y.property.1⟩, ⟨_,hz,z.property.1⟩⟩⟩

private theorem intersection_single {P E : Set S} (hp : IsPlane L P) (hc : c ∉ P)
    (he : E ∈ L) (hr : c ∈ E) {x y : S} (hx : x ∈ P ∩ E) (hy : y ∈ P ∩ E) : x = y := by
  by_contra h
  exact hc (plane_isClosed hp E he x hx.1 y hy.1 h hx.2 hy.2 hr)

variable [Finite S]

/-- Plane multiplicities retain their exact endpoint assignments. -/
noncomputable def externalPlaneEquiv (hL : IsLinearSpace L) (hb : IsBalanced L)
    (f : Frame L c A B D) :
    (DirectionPoint c A × DirectionPoint c B × DirectionPoint c D) ≃ External L c A B D := by
  apply Equiv.ofBijective (planeOf hL f)
  constructor
  · rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ he
    let P := planeOf hL f (x,y,z)
    have hp := P.property.1
    have hc := P.property.2.1
    have hh : hull L {x.val,y.val,z.val} = hull L {x'.val,y'.val,z'.val} :=
      congrArg Subtype.val he
    obtain ⟨hx,hy,hz⟩ := generators_mem (L := L) (x := x.val) (y := y.val) (z := z.val)
    obtain ⟨hx',hy',hz'⟩ := generators_mem (L := L) (x := x'.val) (y := y'.val) (z := z'.val)
    rw [← hh] at hx' hy' hz'
    have ex := intersection_single hp hc f.lineA f.rootA ⟨hx,x.property.1⟩ ⟨hx',x'.property.1⟩
    have ey := intersection_single hp hc f.lineB f.rootB ⟨hy,y.property.1⟩ ⟨hy',y'.property.1⟩
    have ez := intersection_single hp hc f.lineD f.rootD ⟨hz,z.property.1⟩ ⟨hz',z'.property.1⟩
    exact Prod.ext (Subtype.ext ex) (Prod.ext (Subtype.ext ey) (Subtype.ext ez))
  · rintro ⟨P,hp,hc,⟨x,hxp,hxa⟩,⟨y,hyp,hyb⟩,⟨z,hzp,hzd⟩⟩
    let xa : DirectionPoint c A := ⟨x,hxa,fun h => hc (h ▸ hxp)⟩
    let yb : DirectionPoint c B := ⟨y,hyb,fun h => hc (h ▸ hyp)⟩
    let zd : DirectionPoint c D := ⟨z,hzd,fun h => hc (h ▸ hzp)⟩
    refine ⟨(xa,yb,zd), Subtype.ext ?_⟩
    let Q := planeOf hL f (xa,yb,zd)
    apply Set.eq_of_subset_of_ncard_le (s := Q.val) (t := P)
    · apply hull_subset_closed _ (plane_isClosed hp)
      simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using (show x ∈ P ∧ y ∈ P ∧ z ∈ P from ⟨hxp,hyp,hzp⟩)
    · exact (hb.2 P Q.val hp Q.property.1).le

theorem externalPlane_card (hL : IsLinearSpace L) (hb : IsBalanced L)
    (f : Frame L c A B D) :
    Nat.card (External L c A B D) =
      Nat.card (DirectionPoint c A) * (Nat.card (DirectionPoint c B) * Nat.card (DirectionPoint c D)) := by
  rw [← Nat.card_congr (externalPlaneEquiv hL hb f), Nat.card_prod, Nat.card_prod]

end OMA.S_mo_460505.Projection
