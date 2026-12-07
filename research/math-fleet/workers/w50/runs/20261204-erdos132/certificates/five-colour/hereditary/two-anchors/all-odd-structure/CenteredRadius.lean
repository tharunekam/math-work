import NearDiameterCore

namespace Erdos132.CenteredRadius
open Finset
open Erdos132.CircleIncidence (Plane)
open OddDiameterMoments (lengths)
open PinnedIncidences (deg edges)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

private def third (o x v : Plane) : Plane := WithLp.toLp 2 (fun i => o i+x i-v i)

private theorem square_injective {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : a^2=b^2) : a=b := by
  simpa only [Real.sqrt_sq ha, Real.sqrt_sq hb] using congrArg Real.sqrt h

private theorem third_dist (o x v : Plane) :
    dist o (third o x v)=dist x v ∧ dist x (third o x v)=dist o v := by
  constructor
  · apply square_injective dist_nonneg dist_nonneg
    simp only [DiameterArc.dist_sq_coords]
    change (o 0-(o 0+x 0-v 0))^2+(o 1-(o 1+x 1-v 1))^2=_
    ring
  · apply square_injective dist_nonneg dist_nonneg
    simp only [DiameterArc.dist_sq_coords]
    change (x 0-(o 0+x 0-v 0))^2+(x 1-(o 1+x 1-v 1))^2=_
    ring

private theorem opposite_squares (o x v z : Plane) :
    (dist (third o x v) z)^2+(dist (third o v x) z)^2 =
      2*((dist o z)^2+(dist x v)^2) := by
  simp only [DiameterArc.dist_sq_coords]
  change ((o 0+x 0-v 0)-z 0)^2+((o 1+x 1-v 1)-z 1)^2+
    (((o 0+v 0-x 0)-z 0)^2+((o 1+v 1-x 1)-z 1)^2)=_
  ring

/-- On two circles with distinct centers, a known fiber of size two already
contains any proposed additional intersection point. -/
theorem saturated_intersection {B : Finset Plane} {o x q : Plane} {r d : ℝ}
    (distinct : x≠o) (circle : ∀ y∈B,dist o y=r) (full : deg B x d=2)
    (onCircle : dist o q=r) (onFiber : dist x q=d) : q∈B := by
  classical
  by_contra missing
  let F := (B.erase x).filter (fun y => dist x y=d)
  have cardF : F.card=2 := full
  have noF : q∉F := fun h => missing (mem_erase.mp (mem_filter.mp h).1).2
  have enlarged (y : Plane) (hy : y∈insert q B) : dist o y=r := by
    rcases mem_insert.mp hy with rfl | inside
    · exact onCircle
    · exact circle _ inside
  have bound := NearDiameterCore.circle_bound (insert q B) o x r d distinct enlarged
  have sub : insert q F ⊆ (insert q B).filter (fun y => dist x y=d) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | inside
    · exact mem_filter.mpr ⟨mem_insert_self _ _,onFiber⟩
    · obtain ⟨erased,atX⟩ := mem_filter.mp inside
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mp erased).2,atX⟩
  have large := card_le_card sub
  rw [card_insert_of_notMem noF,cardF] at large
  omega

/-- If every realized chord length has exactly two neighbours at every site
on a common circle, its radius cannot itself be a chord length. -/
theorem radius_absent {B : Finset Plane} {o : Plane} {r : ℝ}
    (circle : ∀ y∈B,dist o y=r)
    (rows : ∀ x∈B,∀d∈lengths B,deg B x d=2) : r∉lengths B := by
  classical
  intro occurs
  have positive : 0<r := CollinearRare.realized_pos occurs
  obtain ⟨⟨x,v⟩,old,edge⟩ := mem_image.mp occurs
  obtain ⟨hx,hv,_⟩ := mem_offDiag.mp old
  change dist x v=r at edge
  have offCenter (z : Plane) (hz : z∈B) : z≠o := by
    intro eq
    have t := circle z hz
    rw [eq,dist_self] at t
    linarith
  let q := third o x v
  let w := third o v x
  have hq : q∈B :=
    saturated_intersection (offCenter x hx) circle (rows x hx r occurs)
      ((third_dist o x v).1.trans edge) ((third_dist o x v).2.trans (circle v hv))
  have hw : w∈B :=
    saturated_intersection (offCenter v hv) circle (rows v hv r occurs)
      ((third_dist o v x).1.trans ((dist_comm v x).trans edge)) ((third_dist o v x).2.trans (circle x hx))
  have sq := opposite_squares o x v w
  change (dist q w)^2+(dist w w)^2=2*((dist o w)^2+(dist x v)^2) at sq
  rw [dist_self,circle w hw,edge] at sq
  have diameter : dist q w=2*r :=
    square_injective dist_nonneg (by positivity) (by nlinarith only [sq])
  have distinct : q≠w := by
    intro eq
    rw [eq,dist_self] at diameter
    linarith
  have used : 2*r∈lengths B := mem_image.mpr ⟨(q,w),mem_offDiag.mpr ⟨hq,hw,distinct⟩,diameter⟩
  have only : (B.erase q).filter (fun z => dist q z=2*r) ⊆ {w} := by
    intro z hz
    obtain ⟨erased,side⟩ := mem_filter.mp hz
    have id := opposite_squares o x v z
    change (dist q z)^2+(dist w z)^2=2*((dist o z)^2+(dist x v)^2) at id
    rw [side,circle z (mem_erase.mp erased).2,edge] at id
    have vanish : (dist w z)^2=0 := by nlinarith only [id]
    exact mem_singleton.mpr (dist_eq_zero.mp (by nlinarith only [vanish] : dist w z=0)).symm
  have count := card_le_card only
  rw [card_singleton] at count
  have impossible := rows q hq (2*r) used
  change ((B.erase q).filter (fun z => dist q z=2*r)).card=2 at impossible
  omega

/-- If the circumradius was absent, adding the center produces precisely one
new radius-pair per old site. -/
theorem center_multiplicity {B : Finset Plane} {o : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀ y∈B,dist o y=r) (missing : r∉lengths B) :
    pairMultiplicity (insert o B) r=B.card := by
  classical
  have out : o∉B := by
    intro h
    have eq := circle o h
    rw [dist_self] at eq
    linarith
  let U := ({o} : Finset Plane) ×ˢ B
  let V := B ×ˢ ({o} : Finset Plane)
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro p hu hv
    exact out ((mem_singleton.mp (mem_product.mp hu).1) ▸ (mem_product.mp hv).1)
  have identify : edges (insert o B) r=U∪V := by
    apply subset_antisymm
    · rintro ⟨x,y⟩ h
      obtain ⟨old,dy⟩ := mem_filter.mp h
      obtain ⟨ix,iy,ne⟩ := mem_offDiag.mp old
      rcases mem_insert.mp ix with rfl | hx <;> rcases mem_insert.mp iy with rfl | hy
      · exact (ne rfl).elim
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,hy⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨hx,mem_singleton_self _⟩)
      · exact (missing (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,dy⟩)).elim
    · rintro ⟨x,y⟩ h
      rcases mem_union.mp h with hu | hv
      · obtain ⟨inX,hy⟩ := mem_product.mp hu
        obtain rfl := mem_singleton.mp inX
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_self _ _,mem_insert_of_mem hy,
          fun e => out (e.symm ▸ hy)⟩,circle _ hy⟩
      · obtain ⟨hx,inY⟩ := mem_product.mp hv
        obtain rfl := mem_singleton.mp inY
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_of_mem hx,mem_insert_self _ _,
          fun e => out (e ▸ hx)⟩,(dist_comm _ _).trans (circle _ hx)⟩
  have count := congrArg Finset.card identify
  rw [PinnedIncidences.twice_multiplicity,card_union_of_disjoint dis] at count
  simp only [U,V,card_product,card_singleton,one_mul,mul_one] at count
  omega

/-- Summing the size-two chord fibers gives the old number of sites as
the multiplicity of each realized chord. -/
theorem equal_multiplicity {B : Finset Plane}
    (rows : ∀ x∈B,∀d∈lengths B,deg B x d=2) {d : ℝ} (h : d∈lengths B) :
    pairMultiplicity B d=B.card := by
  classical
  have count := PinnedIncidences.column B d
  rw [PinnedIncidences.twice_multiplicity] at count
  have same : (∑x∈B,deg B x d)=∑_x∈B,(2:ℕ) := sum_congr rfl (fun x hx => rows x hx d h)
  rw [same] at count
  simp only [sum_const,nsmul_eq_mul] at count
  omega

/-- In a centered extension of a concyclic set with size-two chord fibers,
every realized length has exactly one pair per original site. -/
theorem centered_spectrum {B : Finset Plane} {o : Plane} {r : ℝ}
    (nonempty : B.Nonempty) (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (rows : ∀x∈B,∀d∈lengths B,deg B x d=2) :
    lengths (insert o B)=insert r (lengths B) ∧
    (∀d∈lengths (insert o B),pairMultiplicity (insert o B) d=B.card) ∧
    rareDistances (insert o B)=insert r (lengths B) := by
  classical
  have missing := radius_absent circle rows
  have out : o∉B := by
    intro h
    have eq := circle o h
    rw [dist_self] at eq
    linarith
  obtain ⟨v,hv⟩ := nonempty
  have nr : o≠v := fun e => out (e.symm ▸ hv)
  have newRadius : r∈lengths (insert o B) := mem_image.mpr
    ⟨(o,v),mem_offDiag.mpr ⟨mem_insert_self _ _,mem_insert_of_mem hv,nr⟩,circle v hv⟩
  have spec : lengths (insert o B)=insert r (lengths B) := by
    apply subset_antisymm
    · intro d hd
      obtain ⟨⟨x,y⟩,old,dy⟩ := mem_image.mp hd
      obtain ⟨ix,iy,ne⟩ := mem_offDiag.mp old
      change dist x y=d at dy
      rcases mem_insert.mp ix with rfl | hx <;> rcases mem_insert.mp iy with rfl | hy
      · exact (ne rfl).elim
      · exact mem_insert.mpr (Or.inl (dy.symm.trans (circle _ hy)))
      · exact mem_insert.mpr (Or.inl (dy.symm.trans ((dist_comm _ _).trans (circle _ hx))))
      · exact mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,dy⟩)
    · intro d hd
      rcases mem_insert.mp hd with rfl | old
      · exact newRadius
      · exact EvenDiameterExtension.palette_mono (subset_insert o B) old
  have multiplicities (d : ℝ) (hd : d∈lengths (insert o B)) : pairMultiplicity (insert o B) d=B.card := by
    by_cases isR : d=r
    · subst d
      exact center_multiplicity positive circle missing
    · have old := (mem_insert.mp (spec ▸ hd)).resolve_left isR
      rw [EvenDiameterExtension.unchanged (by rfl : insert o B=insert o B) isR circle]
      exact equal_multiplicity rows old
  refine ⟨spec,multiplicities,?_⟩
  rw [←spec]
  apply subset_antisymm (filter_subset _ _)
  intro d hd
  exact mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,(multiplicities d hd).le.trans
    (card_le_card (subset_insert o B))⟩

end Erdos132.CenteredRadius
#print axioms Erdos132.CenteredRadius.saturated_intersection
#print axioms Erdos132.CenteredRadius.radius_absent
#print axioms Erdos132.CenteredRadius.center_multiplicity
#print axioms Erdos132.CenteredRadius.equal_multiplicity
#print axioms Erdos132.CenteredRadius.centered_spectrum
