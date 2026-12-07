import CircleOrderSix

namespace Erdos132.CircleSharpDefect
open Finset CircleRootEnclosure
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum cross)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical Pointwise

private theorem mono {A B : Finset Plane} (sub : B⊆A) : spectrum B⊆spectrum A := by
  intro d h
  obtain ⟨⟨x,y⟩,old,atD⟩ := mem_image.mp h
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp old
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,atD⟩

private theorem singleton_missing (o : Plane) (d : ℝ) : d∉spectrum {o} := by
  intro h
  obtain ⟨⟨x,y⟩,pair,_⟩ := mem_image.mp h
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp pair
  exact ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)

private theorem quotient_lower {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) (someB : B.Nonempty) :
    B.card≤(units B o/units B o).card := by
  let X := units B o
  obtain ⟨v,hv⟩ := someB
  have hvu : encode o v∈X := mem_image_of_mem _ hv
  have large := CircleMajority.quotient_representations X hvu hvu
  have limited : (CircleMajority.partners X (encode o v/encode o v)).card≤X.card :=
    card_le_card (filter_subset _ _)
  have same : X.card=B.card := units_card hr circle
  change B.card≤(X/X).card
  omega

/-- Every old length other than the circumradius stays rare when the
center is added; in its absence the circumradius is itself a new rare length. -/
theorem original_rare {B : Finset Plane} {o : Plane} {r : ℝ}
    (circle : ∀y∈B,dist o y=r) :
    (spectrum B).erase r⊆rareDistances (insert o B) := by
  classical
  intro d hd
  obtain ⟨different,old⟩ := mem_erase.mp hd
  have sub : B⊆insert o B := subset_insert _ _
  have noCross : cross B {o} d=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ h
    obtain ⟨xy,atD⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp xy
    obtain rfl := mem_singleton.mp hy
    exact different (atD.symm.trans ((dist_comm _ _).trans (circle x hx)))
  have upper := TwoRingGeometry.multiplicity_le_outer_add_cross B {o} d (singleton_missing o d)
  rw [union_singleton,noCross,card_empty,add_zero] at upper
  have bound := TwoRingGeometry.multiplicity_on_circle B o r d (fun y hy => (dist_comm y o).trans (circle y hy))
  have present := mono sub old
  exact mem_filter.mpr ⟨present,CollinearRare.realized_pos present,upper.trans (bound.trans (card_le_card sub))⟩

theorem radius_rare_of_absent {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) (someB : B.Nonempty) (missing : r∉spectrum B) :
    insert r (spectrum B)⊆rareDistances (insert o B) := by
  classical
  have out : o∉B := by
    intro h
    have eq := circle o h
    rw [dist_self] at eq
    linarith
  obtain ⟨v,hv⟩ := someB
  have used : r∈spectrum (insert o B) := mem_image.mpr
    ⟨(o,v),mem_offDiag.mpr ⟨mem_insert_self _ _,mem_insert_of_mem hv,fun e => out (e.symm ▸ hv)⟩,circle v hv⟩
  have upper := TwoRingGeometry.multiplicity_le_outer_add_cross {o} B r missing
  have zero : pairMultiplicity {o} r=0 := by
    unfold pairMultiplicity
    simp
  have cap : (cross {o} B r).card≤B.card := by
    apply le_trans (card_le_card (filter_subset _ _))
    simp
  rw [singleton_union,zero,zero_add] at upper
  intro d hd
  rcases mem_insert.mp hd with rfl | old
  · exact mem_filter.mpr ⟨used,CollinearRare.realized_pos used,
      upper.trans (cap.trans (card_le_card (subset_insert o B)))⟩
  · exact original_rare circle (mem_erase.mpr ⟨fun eq => missing (eq ▸ old),old⟩)

/-- If the optional-center configuration falls below half the site count,
the deficit is precisely one and the integer part of half the size is
a multiple of three. -/
theorem center_structure {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) (size : 5≤(insert o B).card)
    (low : (rareDistances (insert o B)).card<(insert o B).card/2) :
    (rareDistances (insert o B)).card+1=(insert o B).card/2 ∧ 3∣((insert o B).card/2) ∧
      (units B o/units B o).card=2*((insert o B).card/2) ∧
      2*(units B o/units B o).card<3*(units B o).card := by
  classical
  let n := (insert o B).card
  let k := n/2
  let s := (spectrum B).card
  let R := (rareDistances (insert o B)).card
  let X := units B o
  let t := (X/X).card
  change 5≤n at size
  change R<k at low
  have out : o∉B := by
    intro ho
    have eq := circle o ho
    rw [dist_self] at eq
    linarith
  have order : n=B.card+1 := card_insert_of_notMem out
  have present : B.Nonempty := card_pos.mp (by omega)
  have lb : B.card≤t := quotient_lower hr circle present
  have ub : t≤2*s+1 := quotient_card hr circle
  have half : B.card/2≤s := by omega
  have deficit : ((spectrum B).erase r).card≤R := card_le_card (original_rare circle)
  have old : r∈spectrum B := by
    by_contra missing
    have good := card_le_card (radius_rare_of_absent hr circle present missing)
    rw [card_insert_of_notMem missing] at good
    change s+1≤R at good
    dsimp [k] at low
    omega
  rw [card_erase_of_mem old] at deficit
  change s-1≤R at deficit
  have maxOld : s≤k := by omega
  have cardX : X.card=B.card := units_card hr circle
  have small : 2*t<3*X.card := by dsimp [k] at maxOld;omega
  have period : 6∣t := CircleOrderSix.six_dvd_period hr circle old small
  obtain ⟨w,hw⟩ := period
  have halfN : k=n/2 := rfl
  have identify : t=2*k := by omega
  change R+1=k ∧ 3∣k ∧ t=2*k ∧ 2*t<3*X.card
  exact ⟨by omega,⟨w,by omega⟩,identify,small⟩

theorem center_defect {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) (size : 5≤(insert o B).card)
    (low : (rareDistances (insert o B)).card<(insert o B).card/2) :
    (rareDistances (insert o B)).card+1=(insert o B).card/2 ∧ 3∣((insert o B).card/2) := by
  have h:=center_structure hr circle size low
  exact ⟨h.1,h.2.1⟩

/-- Every configuration actually losing a rare label has exactly the
regular model that realizes the bound: full circle vertices, or those
vertices with one deletion, together with the circle center. -/
theorem unique_defect_model {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) (size : 5≤(insert o B).card)
    (low : (rareDistances (insert o B)).card<(insert o B).card/2) :
    ∃t : ℕ, ∃ht : 0<t, t=2*((insert o B).card/2) ∧ 6∣t ∧ ∃a : ℂ, ∃ha : a≠0,
      ‖a‖=r ∧ (B=polygonOf t ht (RegularRingCoordinates.chart.symm o) a ha ∨
       ∃v∈polygonOf t ht (RegularRingCoordinates.chart.symm o) a ha,
         B=(polygonOf t ht (RegularRingCoordinates.chart.symm o) a ha).erase v) := by
  classical
  obtain ⟨_,divides,order,small⟩ := center_structure hr circle size low
  have off : o∉B := by intro h;have eq:=circle o h;rw [dist_self] at eq;linarith
  have cardA := card_insert_of_notMem off
  have someB : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨ht,a,ha,scale,sub⟩ := group_cover hr circle someB small
  let P := polygonOf (units B o/units B o).card ht (RegularRingCoordinates.chart.symm o) a ha
  have pCard : P.card=(units B o/units B o).card := polygonOf_card _ _ _ _ _
  have lo := card_le_card sub
  change B.card≤P.card at lo
  obtain ⟨k,hk⟩ := divides
  refine ⟨_,ht,order,⟨k,by omega⟩,a,ha,scale,?_⟩
  by_cases full : P.card=B.card
  · exact Or.inl (eq_of_subset_of_card_le sub full.le)
  · right
    have single : (P \ B).card=1 := by rw [card_sdiff_of_subset sub];omega
    obtain ⟨v,eq⟩ := card_eq_one.mp single
    have vm : v∈P \ B := by rw [eq];exact mem_singleton_self _
    obtain ⟨vp,out⟩ := mem_sdiff.mp vm
    refine ⟨v,vp,?_⟩
    ext z
    constructor
    · intro h
      exact mem_erase.mpr ⟨fun e => out (e ▸ h),sub h⟩
    · intro h
      obtain ⟨ne,zp⟩ := mem_erase.mp h
      by_contra missing
      have no : z∈P \ B := mem_sdiff.mpr ⟨zp,missing⟩
      rw [eq,mem_singleton] at no
      exact ne no

/-- The pure-circle case already has at least half as many rare labels
as sites, with no exceptional arithmetic residue class. -/
theorem circle_half {A : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀y∈A,dist o y=r) (someA : A.Nonempty) :
    A.card/2≤(rareDistances A).card := by
  have lower := quotient_lower hr circle someA
  have upper := quotient_card hr circle
  have all : spectrum A⊆rareDistances A := by
    intro d hd
    exact mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,
      TwoRingGeometry.multiplicity_on_circle A o r d (fun y hy => (dist_comm y o).trans (circle y hy))⟩
  have more := card_le_card all
  omega

/-- Quantitative specialization for all n≥5: absent the two residues
0 and 1 modulo 6, every optional-center set has at least floor(n/2) rare lengths. -/
theorem optional_center_bound {A : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (size : 5≤A.card) (onCircle : ∀x∈A,x=o ∨ dist o x=r) :
    A.card/2≤(rareDistances A).card ∨
      ((rareDistances A).card+1=A.card/2 ∧ (A.card%6=0 ∨ A.card%6=1)) := by
  classical
  by_cases low : (rareDistances A).card<A.card/2
  · right
    by_cases center : o∈A
    · let B := A.erase o
      have circle (y : Plane) (hy : y∈B) : dist o y=r :=
        (onCircle y (mem_erase.mp hy).2).resolve_left (mem_erase.mp hy).1
      have restore : insert o B=A := insert_erase center
      obtain ⟨count,divides⟩ := center_defect hr circle (by rwa [restore]) (by rwa [restore])
      rw [restore] at count divides
      obtain ⟨w,period⟩ := divides
      exact ⟨count,by omega⟩
    · have circle (y : Plane) (hy : y∈A) : dist o y=r :=
        (onCircle y hy).resolve_left (fun eq => center (eq ▸ hy))
      have lower := circle_half hr circle (card_pos.mp (by omega))
      omega
  · left;omega

end Erdos132.CircleSharpDefect
#print axioms Erdos132.CircleSharpDefect.original_rare
#print axioms Erdos132.CircleSharpDefect.radius_rare_of_absent
#print axioms Erdos132.CircleSharpDefect.center_defect
#print axioms Erdos132.CircleSharpDefect.circle_half
#print axioms Erdos132.CircleSharpDefect.optional_center_bound
#print axioms Erdos132.CircleSharpDefect.center_structure
#print axioms Erdos132.CircleSharpDefect.unique_defect_model
