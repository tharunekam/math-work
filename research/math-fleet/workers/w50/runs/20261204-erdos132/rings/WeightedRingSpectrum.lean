import RingDirectionWeights
import ExactRingPairCount
import RegularRingCross

namespace Erdos132.WeightedRingSpectrum

open Finset
open Erdos132.RegularRingCross (Model)
open Erdos132.RegularRingCoordinates (polygon site rootValue)
open Erdos132.TwoRingGeometry (cross)
open Erdos132.RingCrossCount (Pair direction)
open Erdos132.RingDirectionWeights (offset)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

attribute [local instance] Erdos132.RegularRingCoordinates.rootsFintype

noncomputable def internalSquare {n : ℕ} (a : ℂ) (u : rootsOfUnity n ℂ) : ℝ :=
  (‖a‖*‖rootValue u-1‖)^2

noncomputable def crossSquare {n : ℕ} (P : Model) (u : rootsOfUnity n ℂ) : ℝ :=
  ‖P.base‖^2*Erdos132.RingPhase.chordSq P.ratio (P.phase*rootValue u)

private theorem square_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x=y ↔ x^2=y^2 := by
  constructor
  · intro h; rw [h]
  · intro h
    exact (Real.sqrt_sq hx).symm.trans ((congrArg Real.sqrt h).trans (Real.sqrt_sq hy))

/-- Every oriented internal root direction contributes n ordered edges. At
positive distance, the identity offset automatically contributes zero. -/
theorem internal_directed (n : ℕ) [NeZero n] (c a : ℂ) (ha : a ≠ 0) {d : ℝ} (positive : 0<d) :
    (cross (polygon n c a ha) (polygon n c a ha) d).card =
      (((univ : Finset (rootsOfUnity n ℂ)).erase 1).filter (fun u => internalSquare a u = d^2)).card*n := by
  classical
  let F := site n c a ha
  let test := fun u : rootsOfUnity n ℂ => internalSquare a u = d^2
  have metric (q : Pair n n) : dist (F q.1) (F q.2)^2 = internalSquare a (offset (dvd_refl n) q) := by
    change dist (site n c a ha q.1) (site n c a ha q.2)^2 = internalSquare a (q.1/q.2)
    simp only [Erdos132.RegularRingCoordinates.internal_distance,internalSquare]
  have fsets : (univ : Finset (Pair n n)).filter (fun q => dist (F q.1) (F q.2)=d) =
      univ.filter (fun q => test (offset (dvd_refl n) q)) := by
    ext q
    simp only [mem_filter,mem_univ,true_and]
    rw [square_iff dist_nonneg positive.le,metric]
  have noid : ¬test 1 := by
    change ¬(‖a‖*‖rootValue (1 : rootsOfUnity n ℂ)-1‖)^2 = d^2
    have one : rootValue (1 : rootsOfUnity n ℂ) = 1 := rfl
    rw [one,sub_self,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    exact Ne.symm (pow_ne_zero 2 positive.ne')
  have erase : (univ : Finset (rootsOfUnity n ℂ)).filter test = (univ.erase 1).filter test := by
    ext u
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
    exact ⟨fun h => ⟨fun eq => noid (eq ▸ h),h⟩,And.right⟩
  change (cross (univ.map F) (univ.map F) d).card = _
  rw [Erdos132.ExactRingPairCount.cross_indexed,fsets,
    Erdos132.RingDirectionWeights.weighted (dvd_refl n) test,erase]

/-- Every oriented cross direction contributes exactly m pairs whenever
m divides n. The relative rotation can be arbitrary. -/
theorem cross_directed (P : Model) (n m : ℕ) [NeZero n] [NeZero m] (divides : m ∣ n)
    {d : ℝ} (positive : 0 < d) :
    (cross (P.outer n) (P.inner m) d).card =
      ((univ : Finset (rootsOfUnity n ℂ)).filter (fun u => crossSquare P u = d^2)).card*m := by
  classical
  let X := site n P.center P.outerScale P.outer_ne
  let Y := site m P.center P.base P.base_ne
  let test := fun u : rootsOfUnity n ℂ => crossSquare P u = d^2
  have metric (q : Pair n m) : dist (X q.1) (Y q.2)^2 = crossSquare P (offset divides q) := by
    exact P.cross_square q
  have fsets : (univ : Finset (Pair n m)).filter (fun q => dist (X q.1) (Y q.2)=d) =
      univ.filter (fun q => test (offset divides q)) := by
    ext q
    simp only [mem_filter,mem_univ,true_and]
    rw [square_iff dist_nonneg positive.le,metric]
  change (cross (univ.map X) (univ.map Y) d).card = _
  rw [Erdos132.ExactRingPairCount.cross_indexed,fsets,
    Erdos132.RingDirectionWeights.weighted divides test]

/-- Exact canonical unordered multiplicity. The weights of all internal
oriented offsets are halved jointly; the cross offsets already count each
unordered cross edge only once. -/
theorem physical_multiplicity (P : Model) (n m : ℕ) [NeZero n] [NeZero m]
    (divides : m ∣ n) {d : ℝ} (positive : 0 < d) :
    pairMultiplicity (P.outer n ∪ P.inner m) d =
      ((((univ : Finset (rootsOfUnity n ℂ)).erase 1).filter
          (fun u => internalSquare P.outerScale u = d^2)).card*n+
       (((univ : Finset (rootsOfUnity m ℂ)).erase 1).filter
          (fun u => internalSquare P.base u = d^2)).card*m)/2+
       ((univ : Finset (rootsOfUnity n ℂ)).filter
          (fun u => crossSquare P u = d^2)).card*m := by
  rw [Erdos132.ExactRingPairCount.union_multiplicity _ _ (P.disjoint n m) positive]
  have out := internal_directed n P.center P.outerScale P.outer_ne positive
  have inn := internal_directed m P.center P.base P.base_ne positive
  change (cross (P.outer n) (P.outer n) d).card = _ at out
  change (cross (P.inner m) (P.inner m) d).card = _ at inn
  rw [out,inn,cross_directed P n m divides positive]

end Erdos132.WeightedRingSpectrum
#print axioms Erdos132.WeightedRingSpectrum.internal_directed
#print axioms Erdos132.WeightedRingSpectrum.cross_directed
#print axioms Erdos132.WeightedRingSpectrum.physical_multiplicity
