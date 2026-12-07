import TerminalDiameterStars

namespace Erdos132.TerminalStarIncidences

open Finset EuclideanGeometry Erdos132.CircleIncidence
open Erdos132.TerminalCircleCover (spectrum count)
open Erdos132.TerminalStarBudget (Star certified)
open Erdos132.CommonRadiusDirections (wedge)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A pinned certificate with the site and radius retained as indices. -/
def Pin (A : Finset Plane) (o : Plane) (d : ℝ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, dist o x=d ∧ dist o y=d ∧ dist o z=d ∧
    wedge (o,x) (o,y)≠0 ∧ wedge (o,x) (o,z)≠0 ∧ wedge (o,y) (o,z)≠0

noncomputable def pins (A : Finset Plane) : Finset (Plane × ℝ) :=
  (A ×ˢ spectrum A).filter (fun p => Pin A p.1 p.2)

noncomputable def centers (A : Finset Plane) : Finset Plane := (pins A).image Prod.fst

theorem radius_image (A : Finset Plane) : certified A=(pins A).image Prod.snd := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨realized,o,ho,hits⟩ := mem_filter.mp hd
    exact mem_image.mpr ⟨(o,d),mem_filter.mpr ⟨mem_product.mpr ⟨ho,realized⟩,hits⟩,rfl⟩
  · intro hd
    obtain ⟨⟨o,r⟩,h,rfl⟩ := mem_image.mp hd
    obtain ⟨prod,localStar⟩ := mem_filter.mp h
    obtain ⟨ho,realized⟩ := mem_product.mp prod
    exact mem_filter.mpr ⟨realized,o,ho,localStar⟩

private theorem limited {A S : Finset Plane} (sub : S ⊆ A) {o b : Plane} {d : ℝ}
    (ho : o ∈ S) (farthest : ∀ x ∈ S, dist x b≤dist o b) (realized : d ∈ spectrum A)
    (quiet : o ∉ centers A) : (sitesOn S ⟨o,d⟩).card≤2 := by
  classical
  by_contra! many
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp many
  have data {s : Plane} (h : s ∈ sitesOn S ⟨o,d⟩) : s ∈ S ∧ dist o s=d := by
    obtain ⟨site,on⟩ := mem_filter.mp h
    exact ⟨site,(dist_comm o s).trans (mem_sphere.mp on)⟩
  obtain ⟨sx,dx⟩ := data hx
  obtain ⟨sy,dy⟩ := data hy
  obtain ⟨sz,dz⟩ := data hz
  have transverse {v w : Plane} (hv : v ∈ S) (hw : w ∈ S) (ne : v≠w)
      (dv : dist o v=d) (dw : dist o w=d) : wedge (o,v) (o,w)≠0 :=
    CommonRadiusDirections.transverse o v w ne
      (TerminalDiameterStars.not_midpoint o b v w ne (farthest v hv) (farthest w hw))
      (dv.trans dw.symm)
  have mounted : Pin A o d := ⟨x,sub sx,y,sub sy,z,sub sz,dx,dy,dz,
    transverse sx sy xy dx dy,transverse sx sz xz dx dz,transverse sy sz yz dy dz⟩
  exact quiet (mem_image.mpr ⟨(o,d),mem_filter.mpr ⟨mem_product.mpr ⟨sub ho,realized⟩,mounted⟩,rfl⟩)

/-- The number of sites left after removing all certified centers is at most
four times the number of terminal radii, with the closed-annulus endpoint. -/
theorem unpinned (A : Finset Plane) : (A \ centers A).card≤4*count A := by
  classical
  let S := A \ centers A
  have sub : S ⊆ A := sdiff_subset
  change S.card≤_
  by_cases small : S.card≤1
  · have pos : 0<count A := by unfold count; omega
    omega
  obtain ⟨x,hx,y,hy,different⟩ := one_lt_card.mp (by omega : 1<S.card)
  let P := S ×ˢ S
  have occupied : P.Nonempty := ⟨(x,y),mem_product.mpr ⟨hx,hy⟩⟩
  obtain ⟨⟨a,b⟩,edge,maximal⟩ := P.exists_max_image (fun e => dist e.1 e.2) occupied
  obtain ⟨ha,hb⟩ := mem_product.mp edge
  let D := dist a b
  have upper (v w : Plane) (hv : v ∈ S) (hw : w ∈ S) : dist v w≤D :=
    maximal (v,w) (mem_product.mpr ⟨hv,hw⟩)
  have positive : 0<D := lt_of_lt_of_le (dist_pos.mpr different) (upper x y hx hy)
  let J := TerminalAnnulus.closed (spectrum A) (D/2)
  have jsize : J.card≤count A := TerminalAnnulus.closed_card _ _ (by linarith)
  let shell (o : Plane) := J.biUnion (fun d => sitesOn S ⟨o,d⟩)
  have side {o w : Plane} (ho : o ∈ S) (far : ∀ v ∈ S,dist v w≤dist o w) :
      (shell o).card≤2*count A := by
    have two (d : ℝ) (hd : d ∈ J) : (sitesOn S ⟨o,d⟩).card≤2 :=
      limited sub ho far (mem_filter.mp hd).1 (mem_sdiff.mp ho).2
    calc
      _ ≤ ∑ d ∈ J, (sitesOn S ⟨o,d⟩).card := card_biUnion_le
      _ ≤ ∑ _d ∈ J, 2 := sum_le_sum two
      _ = J.card*2 := by simp
      _ ≤ 2*count A := by omega
  have first := side ha (fun v hv => upper v b hv hb)
  have last : (shell b).card≤2*count A := side hb (w:=a) (fun v hv => by
    simpa only [dist_comm b a] using upper v a hv ha)
  have cover : S ⊆ shell a ∪ shell b := by
    intro z hz
    have one (o : Plane) (ho : o ∈ S) (large : D/2≤dist z o) : z ∈ shell o := by
      have pos : 0<dist z o := by linarith
      have inside : dist z o ∈ spectrum A :=
        mem_image.mpr ⟨(z,o),mem_offDiag.mpr ⟨sub hz,sub ho,dist_pos.mp pos⟩,rfl⟩
      have band : dist z o ∈ J := mem_filter.mpr ⟨inside,large,by
        have h := upper z o hz ho
        linarith⟩
      exact mem_biUnion.mpr ⟨dist z o,band,mem_filter.mpr ⟨hz,mem_sphere.mpr rfl⟩⟩
    by_cases large : D/2≤dist z a
    · exact mem_union_left _ (one a ha large)
    · have tri := dist_triangle a z b
      rw [dist_comm a z] at tri
      exact mem_union_right _ (one b hb (by dsimp [D] at large ⊢; linarith))
  have n := (card_le_card cover).trans (card_union_le (shell a) (shell b))
  omega

/-- R plus the number of physically different site/radius constraints grows
linearly, even if the certified radii and centers both vary with the set. -/
theorem linear (A : Finset Plane) :
    A.card≤4*((rareDistances A).card+1)+5*(pins A).card := by
  classical
  have decomposed := card_sdiff_add_card_inter A (centers A)
  have base := unpinned A
  have centersBound : (centers A).card≤(pins A).card := card_image_le
  have inside : (A ∩ centers A).card≤(centers A).card := card_le_card inter_subset_right
  have radiusBound : (certified A).card≤(pins A).card := by
    rw [radius_image]
    exact card_image_le
  have one := card_le_card (TerminalStarBudget.terminal_subset A)
  have two := card_union_le (rareDistances A) (certified A)
  unfold count at base
  omega

end Erdos132.TerminalStarIncidences

#print axioms Erdos132.TerminalStarIncidences.radius_image
#print axioms Erdos132.TerminalStarIncidences.unpinned
#print axioms Erdos132.TerminalStarIncidences.linear
