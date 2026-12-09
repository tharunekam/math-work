import FivePositivePointSupport
import FiveSplitFibreOrders

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

/-- The actual split fibre in the source-local integral closure gives
the complete corrected point ideal in the global target normalization.
The two surviving primes have multiplicity one and every pole contributes
exactly the inverse of the constructed infinity ideal. -/
theorem complete_split_point_factorization
    {k R A L : Type*} [Field k] [CommRing R] [IsDedekindDomain R]
    [CommRing A] [Field L] [Algebra R L] [IsFractionRing R L]
    [Algebra A L] [IsDedekindDomain (integralClosure A L)]
    [Algebra R (integralClosure A L)]
    [IsScalarTower R (integralClosure A L) L]
    [IsFractionRing (integralClosure A L) L]
    (P : k[X]) (degree : P.natDegree = 5)
    (u v : k) (point : v ^ 2 = P.eval u)
    [(pointIdeal P u v).IsPrime]
    [Algebra (doubleCover P) A]
    [IsLocalization (pointIdeal P u v).primeCompl A]
    (coefficientMap : k →+* R)
    (j : doubleCover P →+* L) (injective : Function.Injective j)
    (coefficients : ∀ c : k, j (scalar P c) = algebraMap R L (coefficientMap c))
    (compatible : (algebraMap A L).comp (algebraMap (doubleCover P) A) = j)
    (source : doubleCover P →+* integralClosure A L)
    (source_coordinates : ∀ a, algebraMap (integralClosure A L) L (source a) = j a)
    (q₀ q₁ : HeightOneSpectrum (integralClosure A L)) (distinct : q₁ ≠ q₀)
    (split : (pointIdeal P u v).map source = q₀.asIdeal * q₁.asIdeal)
    (p₀ p₁ : HeightOneSpectrum R)
    (contraction₀ : q₀.asIdeal.under R = p₀.asIdeal)
    (contraction₁ : q₁.asIdeal.under R = p₁.asIdeal) :
    normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
        (j (scalar P u)) (j (scalar P v)) =
      (p₀.asIdeal : FractionalIdeal R⁰ L) *
        (p₁.asIdeal : FractionalIdeal R⁰ L) *
        (infinityPullback (R := R) (j (xcoord P)) (j (ycoord P)))⁻¹ := by
  classical
  let D := integralClosure A L
  have differences := embedded_coordinate_differences_nonzero P j injective u v
  have zero_differences := embedded_coordinate_differences_nonzero P j injective 0 0
  have nonzero_x : j (xcoord P) ≠ 0 := by
    simpa only [_root_.map_zero, sub_zero] using zero_differences.1
  have nonzero_y : j (ycoord P) ≠ 0 := by
    simpa only [_root_.map_zero, sub_zero] using zero_differences.2
  have source_nonzero (a : doubleCover P) (nonzero : j a ≠ 0) : source a ≠ 0 := by
    intro zero
    apply nonzero
    rw [← source_coordinates, zero, _root_.map_zero]
  have source_x : source (xcoord P) ≠ 0 := source_nonzero _ nonzero_x
  have source_y : source (ycoord P) ≠ 0 := source_nonzero _ nonzero_y
  have source_dx : source (xcoord P) - source (scalar P u) ≠ 0 := by
    rw [← _root_.map_sub]
    apply source_nonzero
    simpa only [_root_.map_sub] using differences.1
  have source_dy : source (ycoord P) - source (scalar P v) ≠ 0 := by
    rw [← _root_.map_sub]
    apply source_nonzero
    simpa only [_root_.map_sub] using differences.2
  have split_pair :
      Ideal.span {source (xcoord P) - source (scalar P u)} ⊔
        Ideal.span {source (ycoord P) - source (scalar P v)} =
        q₀.asIdeal * q₁.asIdeal := by
    rw [sup_comm]
    simpa only [pointIdeal, Ideal.map_sup, Ideal.map_span,
      Set.image_singleton, _root_.map_sub] using split
  have split_pair_reverse :
      Ideal.span {source (xcoord P) - source (scalar P u)} ⊔
        Ideal.span {source (ycoord P) - source (scalar P v)} =
        q₁.asIdeal * q₀.asIdeal := by
    rw [mul_comm]
    exact split_pair
  have distinct_global : p₁ ≠ p₀ := by
    intro equal
    apply distinct
    exact overring_height_one_eq (L := L) p₀ q₁ q₀
      (contraction₁.trans (congrArg HeightOneSpectrum.asIdeal equal)) contraction₀
  have count₀ :
      FractionalIdeal.count L p₀
        (normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
          (j (scalar P u)) (j (scalar P v))) = 1 := by
    simpa only [source_coordinates] using
      split_normalized_point_count (L := L) p₀ q₀ q₁ contraction₀ distinct
        (source (xcoord P)) (source (ycoord P)) (source (scalar P u))
        (source (scalar P v)) source_x source_y source_dx source_dy split_pair
  have count₁ :
      FractionalIdeal.count L p₁
        (normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
          (j (scalar P u)) (j (scalar P v))) = 1 := by
    simpa only [source_coordinates] using
      split_normalized_point_count (L := L) p₁ q₁ q₀ contraction₁ distinct.symm
        (source (xcoord P)) (source (ycoord P)) (source (scalar P u))
        (source (scalar P v)) source_x source_y source_dx source_dy split_pair_reverse
  have boundary₀ : FractionalIdeal.count L p₀
      (infinityPullback (R := R) (j (xcoord P)) (j (ycoord P))) = 0 := by
    simpa only [source_coordinates] using
      overring_regular_infinity_count (L := L) p₀ q₀ contraction₀
        (source (xcoord P)) (source (ycoord P)) source_x source_y
  have boundary₁ : FractionalIdeal.count L p₁
      (infinityPullback (R := R) (j (xcoord P)) (j (ycoord P))) = 0 := by
    simpa only [source_coordinates] using
      overring_regular_infinity_count (L := L) p₁ q₁ contraction₁
        (source (xcoord P)) (source (ycoord P)) source_x source_y
  have regular_zero (r : HeightOneSpectrum R) (different₀ : r ≠ p₀)
      (different₁ : r ≠ p₁)
      (regular : 0 ≤ fractionalPlace r (j (xcoord P)))
      (boundary : FractionalIdeal.count L r
        (infinityPullback (R := R) (j (xcoord P)) (j (ycoord P))) = 0) :
      FractionalIdeal.count L r
        (normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
          (j (scalar P u)) (j (scalar P v))) = 0 := by
    have units (c : k) (nonzero : c ≠ 0) :
        fractionalPlace r (j (scalar P c)) = 0 := by
      rw [coefficients]
      exact fractionalPlace_unit r (coefficientMap c)
        ((isUnit_iff_ne_zero.mpr nonzero).map coefficientMap)
    have regular_functions := curve_regular_function_values P
      (fractionalPlace r) j units regular
    have nonnegative (a : doubleCover P) (nonzero : j a ≠ 0) :
        0 ≤ FractionalIdeal.count L r (FractionalIdeal.spanSingleton R⁰ (j a)) := by
      have value := regular_functions a
      rw [fractionalPlace_nonzero r (j a) nonzero] at value
      exact_mod_cast value
    have lower : 0 ≤ FractionalIdeal.count L r
        (normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
          (j (scalar P u)) (j (scalar P v))) := by
      rw [normalized_point_regular_count r _ _ _ _ differences.1 differences.2 boundary]
      apply le_min
      · simpa only [_root_.map_sub] using
          nonnegative (xcoord P - scalar P u)
            (by simpa only [_root_.map_sub] using differences.1)
      · simpa only [_root_.map_sub] using
          nonnegative (ycoord P - scalar P v)
            (by simpa only [_root_.map_sub] using differences.2)
    have upper : FractionalIdeal.count L r
        (normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
          (j (scalar P u)) (j (scalar P v))) ≤ 0 := by
      apply le_of_not_gt
      intro positive
      obtain ⟨q, contraction⟩ := positive_point_normalization_prime P u v point
        coefficientMap j injective coefficients compatible r regular positive
      have raw_positive : 0 < FractionalIdeal.count L r
          (FractionalIdeal.spanSingleton R⁰
              (algebraMap D L (source (xcoord P) - source (scalar P u))) +
            FractionalIdeal.spanSingleton R⁰
              (algebraMap D L (source (ycoord P) - source (scalar P v)))) := by
        rw [normalized_point_regular_count r _ _ _ _
          differences.1 differences.2 boundary] at positive
        simpa only [_root_.map_sub, source_coordinates,
          count_add r _ _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr differences.1)
            (FractionalIdeal.spanSingleton_ne_zero_iff.mpr differences.2)] using positive
      rcases positive_split_pair_prime r q q₀ q₁ contraction
          (source (xcoord P) - source (scalar P u))
          (source (ycoord P) - source (scalar P v))
          source_dx source_dy split_pair raw_positive with first | second
      · apply different₀
        apply HeightOneSpectrum.ext
        exact contraction.symm.trans ((congrArg (fun t : HeightOneSpectrum D =>
          t.asIdeal.under R) first).trans contraction₀)
      · apply different₁
        apply HeightOneSpectrum.ext
        exact contraction.symm.trans ((congrArg (fun t : HeightOneSpectrum D =>
          t.asIdeal.under R) second).trans contraction₁)
    exact le_antisymm upper lower
  have prime₀_nonzero : (p₀.asIdeal : FractionalIdeal R⁰ L) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr p₀.ne_bot
  have prime₁_nonzero : (p₁.asIdeal : FractionalIdeal R⁰ L) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr p₁.ne_bot
  have boundary_nonzero := infinityPullback_nonzero (R := R) (j (xcoord P)) (j (ycoord P))
  have right_nonzero :
      (p₀.asIdeal : FractionalIdeal R⁰ L) *
        (p₁.asIdeal : FractionalIdeal R⁰ L) *
        (infinityPullback (R := R) (j (xcoord P)) (j (ycoord P)))⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero prime₀_nonzero prime₁_nonzero) (inv_ne_zero boundary_nonzero)
  have counts (r : HeightOneSpectrum R) :
      FractionalIdeal.count L r
          (normalizedPointPullback (R := R) (j (xcoord P)) (j (ycoord P))
            (j (scalar P u)) (j (scalar P v))) =
        FractionalIdeal.count L r
          ((p₀.asIdeal : FractionalIdeal R⁰ L) *
            (p₁.asIdeal : FractionalIdeal R⁰ L) *
            (infinityPullback (R := R) (j (xcoord P)) (j (ycoord P)))⁻¹) := by
    rw [FractionalIdeal.count_mul L r
      (mul_ne_zero prime₀_nonzero prime₁_nonzero) (inv_ne_zero boundary_nonzero),
      FractionalIdeal.count_mul L r prime₀_nonzero prime₁_nonzero,
      FractionalIdeal.count_inv]
    by_cases first : r = p₀
    · subst r
      rw [count₀, boundary₀, FractionalIdeal.count_self,
        FractionalIdeal.count_maximal_coprime L p₀ distinct_global]
      norm_num
    by_cases second : r = p₁
    · subst r
      rw [count₁, boundary₁, FractionalIdeal.count_self,
        FractionalIdeal.count_maximal_coprime L p₁ distinct_global.symm]
      norm_num
    rw [FractionalIdeal.count_maximal_coprime L r first.symm,
      FractionalIdeal.count_maximal_coprime L r second.symm]
    rcases complete_boundary_orders coefficientMap P degree j injective coefficients r with
      regular | ⟨e, _, _, _, infinity_order, point_order⟩
    · rw [regular_zero r first second regular.1 regular.2, regular.2]
      norm_num
    · rw [point_order u v, infinity_order]
      ring
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization'
      (normalizedPointPullback_nonzero (R := R) _ _ _ _ differences.1),
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' right_nonzero]
  apply finprod_congr
  intro r
  rw [counts r]

#print axioms complete_split_point_factorization

end
end BealCM.FiveFibre.ProjectiveCorrespondence
