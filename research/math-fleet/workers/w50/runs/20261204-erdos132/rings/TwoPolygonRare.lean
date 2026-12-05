import PolygonFiniteReduction
import SmallRingCertified
import CertifiedSectorWitness
import NormalizedDisjointRows
import RegularOverlapCollision

namespace Erdos132.TwoPolygonRare

open Finset Erdos132.RegularRingCross (Model)
open Erdos132.RegularRingCoordinates (polygon)
open Erdos132.RegularChordOrder (count sqChord internalSpectrum crossSpectrum)
open Erdos132.RegularCyclotomicCosine (zeta zeta_primitive)
open Erdos132.SmallRingWitnessData Erdos132.SmallRingGrade Erdos132.SmallRingCatalogue
open Erdos132.RegularSectorValues Erdos132.RegularFirstCollision
open Erdos132.WeightedChordWitness (Witnesses total inverseTotal certificate_either)
open Erdos132.SectorActualBudget (blockTotal fixed_inner fixed_outer)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Turn an equality of two normalized real chord lengths at a specified parity
into two physically realized bounded frequencies for that normalization. -/
theorem overlap_witnesses (table : strata.toList.all grade = true)
    {n m p s : ℕ} (permitted : allowed n m) (hp : p ≤ 1)
    (orientation : s=n ∨ s=m) (df : s∣n) (dv : (if s=n then m else n)∣n)
    {r : ℝ} (hr : 0<r) (hne : r≠1) (j : Fin (count n p)) (i : Fin (s/2))
    (eq : sqChord n p r 1 j.val = sqChord s 0 1 1 (i.val+1)) :
    Witnesses 2 (n+m) (blockTotal n m p s r) := by
  have hn := permitted.1
  have hm := permitted.2.2.1
  have hi := i.isLt
  have hj := j.isLt
  change j.val < (n+2-p)/2 at hj
  have equal : (PolygonResiduePairs.crossSector n m p j.val).magnitude (zeta n) (r:ℂ) =
      (PolygonResiduePairs.fixedSector n s (i.val+1)).magnitude (zeta n) (r:ℂ) := by
    rw [cross_sector_value (n:=n) (m:=m) (p:=p) (j:=j.val) (by omega) hp (by omega) r,
      fixed_sector_value (n:=n) (s:=s) (k:=i.val+1) (by omega) (by omega) df (by omega) r,eq]
  obtain ⟨r0,r1,rm⟩ := ratio_conditions hr zero_lt_one hne
  simp only [div_one] at r0 r1 rm
  obtain ⟨a,ha,b,hb,ab,wa,wb⟩ := SmallRingCertified.from_collision table permitted hp
    orientation hi hj (zeta_primitive (n:=n) (by omega)) equal r0 r1 rm
  exact CertifiedSectorWitness.witnesses_of_rows (by omega) hm hp df dv hr hne ha hb ab wa wb

theorem model (table : strata.toList.all grade = true) (P : Model)
    (n m : ℕ) [NeZero n] [NeZero m] (orders : m≤n) (size : 5≤n+m) :
    2 ≤ (rareDistances (P.outer n ∪ P.inner m)).card := by
  classical
  by_cases good : 2 ≤ (rareDistances (P.outer n ∪ P.inner m)).card
  · exact good
  have poor : (rareDistances (P.outer n ∪ P.inner m)).card ≤ 1 := by omega
  obtain ⟨permitted,phase⟩ := PolygonFiniteReduction.necessary P n m orders size poor
  have hn : 2≤n := le_trans (by decide : 2≤3) permitted.1
  have hm := permitted.2.2.1
  have divides := permitted.2.2.2.2.1
  apply certificate_either P n m 2 hn divides phase
  intro p hp
  let C := crossSpectrum n p P.ratio 1
  by_cases outer : Disjoint C (internalSpectrum n P.ratio)
  · by_cases inner : Disjoint C (internalSpectrum m 1)
    · left
      apply NormalizedDisjointRows.two_witnesses hn hm orders hp P.ratio_pos P.unequal
      apply disjoint_left.mpr
      intro x hc hu
      rcases mem_union.mp hu with ho|hi
      · exact disjoint_left.mp outer hc ho
      · exact disjoint_left.mp inner hc hi
    · left
      have two : 2≤m := by
        by_contra! small
        have one : m=1 := by omega
        apply inner
        simp [one,internalSpectrum]
      obtain ⟨j,i,eq⟩ := right_overlap hn two hp P.ratio 1 one_ne_zero inner
      have other : (if m=n then m else n) ∣ n := by
        split
        · exact divides
        · exact dvd_refl n
      have w := overlap_witnesses table permitted hp (Or.inr rfl) divides other
        P.ratio_pos P.unequal j i (by simpa only [div_one] using eq)
      exact (show blockTotal n m p m P.ratio = total n m p P.ratio from
        funext (fixed_inner n m p P.ratio)) ▸ w
  · right
    obtain ⟨j,i,eq⟩ := left_overlap hn hn hp P.ratio 1 P.ratio_pos.ne' outer
    have ne : P.ratio⁻¹≠1 := by
      intro h
      exact P.unequal (by simpa using congrArg Inv.inv h)
    have other : (if n=n then m else n) ∣ n := by simpa using divides
    have w := overlap_witnesses table permitted hp (Or.inl rfl) (dvd_refl n) other
      (inv_pos.mpr P.ratio_pos) ne j i (by simpa only [one_div] using eq)
    exact (show blockTotal n m p n P.ratio⁻¹ = inverseTotal n m p P.ratio⁻¹ from
      funext (fixed_outer n m p P.ratio⁻¹)) ▸ w

private theorem ordered (table : strata.toList.all grade = true) {n m : ℕ} [NeZero n] [NeZero m]
    (orders : m ≤ n) (c a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (radii : ‖a‖ ≠ ‖b‖)
    (sites : 5 ≤ n+m) :
    2 ≤ (rareDistances (polygon n c a ha ∪ polygon m c b hb)).card := by
  obtain ⟨P,hA,hB⟩ := RegularRingCross.exists_polygon_model n m c a b ha hb radii
  simpa only [hA,hB] using model table P n m orders sites

theorem all_orders (table : strata.toList.all grade = true) {n m : ℕ} [NeZero n] [NeZero m]
    (c a b : ℂ) (ha : a≠0) (hb : b≠0) (radii : ‖a‖ ≠ ‖b‖) (sites : 5 ≤ n+m) :
    2 ≤ (rareDistances (polygon n c a ha ∪ polygon m c b hb)).card := by
  rcases le_total m n with mn|nm
  · exact ordered table mn c a b ha hb radii sites
  · simpa only [Finset.union_comm (polygon m c b hb)] using
      ordered table nm c b a hb ha radii.symm (show 5 ≤ m+n by omega)

end Erdos132.TwoPolygonRare
#print axioms Erdos132.TwoPolygonRare.overlap_witnesses
#print axioms Erdos132.TwoPolygonRare.model
#print axioms Erdos132.TwoPolygonRare.all_orders
