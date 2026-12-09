import FiveMonogenicDenominatorUnit
import FiveRealCorrespondencePolynomials
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.Tactic.NormNum

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open BealCM.RealCorrespondence
noncomputable section

/-- Both residue values control the two denominators of the actual
second fixed-chart projection. The resulting coordinates are elements
of the actual integral closure and retain all fibre evaluations. -/
theorem correspondence_second_coordinates_integral
    {R L k : Type*} [CommRing R] [Field L] [Algebra R L]
    [Field k] [CharZero k]
    (red : R →+* k) [IsLocalHom red]
    (z : L) (integral : IsIntegral R z) (b c : R)
    (quadratic : z ^ 2 + algebraMap R L b * z + algebraMap R L c = 0)
    (z₀ z₁ : k) (linear : red b = -(z₀ + z₁)) (constant : red c = z₀ * z₁)
    (a B root s v exceptional shift scale ordinateScale : R)
    (denominator₀ : ordinateDenominator (red a) (red root) (red s) (red v) z₀ ≠ 0)
    (denominator₁ : ordinateDenominator (red a) (red root) (red s) (red v) z₁ ≠ 0)
    (finite₀ : z₀ - red exceptional ≠ 0) (finite₁ : z₁ - red exceptional ≠ 0) :
    let D := integralClosure R L
    let θ : D := ⟨z, integral⟩
    let f := algebraMap R L
    ∃ X Y : D,
      (X : L) = f shift + f scale / (z - f exceptional) ∧
      (Y : L) = f ordinateScale *
        secondOrdinate (f a) (f B) (f root) (f s) (f v) z /
          (z - f exceptional) ^ 3 ∧
      ∀ (evaluation : D →+* k) (t : k),
        (∀ r, evaluation (algebraMap R D r) = red r) →
        evaluation θ = t →
        evaluation X = red shift + red scale / (t - red exceptional) ∧
        evaluation Y = red ordinateScale *
          secondOrdinate (red a) (red B) (red root) (red s) (red v) t /
            (t - red exceptional) ^ 3 := by
  let D := integralClosure R L
  let f := algebraMap R D
  let θ : D := ⟨z, integral⟩
  have quadraticD : θ ^ 2 + f b * θ + f c = 0 := by
    apply Subtype.ext
    exact quadratic
  let h₀ := v + (2 * root - 1) * s ^ 3 - root * a
  let h₁ := (1 - root) * s ^ 2
  have firstH : red h₀ + red h₁ * z₀ ≠ 0 := by
    simpa only [h₀, h₁, ordinateDenominator, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_one] using denominator₀
  have secondH : red h₀ + red h₁ * z₁ ≠ 0 := by
    simpa only [h₀, h₁, ordinateDenominator, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_one] using denominator₁
  have hUnit := quadratic_linear_unit_of_residue_values red θ b c h₀ h₁
    quadraticD z₀ z₁ linear constant firstH secondH
  let H := ordinateDenominator (f a) (f root) (f s) (f v) θ
  have hUnit' : IsUnit H := by
    simpa only [H, h₀, h₁, ordinateDenominator, map_add, map_sub, map_mul,
      map_pow, map_ofNat, map_one] using hUnit
  have twoUnit : IsUnit (2 : R) := by
    apply (isUnit_map_iff red _).mp
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0))
  have twoUnitD : IsUnit (2 : D) := by
    simpa only [map_ofNat] using twoUnit.map f
  obtain ⟨denominator, denominatorValue⟩ := twoUnitD.mul hUnit'
  have firstGap : red (-exceptional) + red 1 * z₀ ≠ 0 := by
    have value : red (-exceptional) + red 1 * z₀ = z₀ - red exceptional := by
      simp only [map_neg, map_one, one_mul]
      ring
    rw [value]
    exact finite₀
  have secondGap : red (-exceptional) + red 1 * z₁ ≠ 0 := by
    have value : red (-exceptional) + red 1 * z₁ = z₁ - red exceptional := by
      simp only [map_neg, map_one, one_mul]
      ring
    rw [value]
    exact finite₁
  have gapUnit := quadratic_linear_unit_of_residue_values red θ b c (-exceptional) 1
    quadraticD z₀ z₁ linear constant firstGap secondGap
  have gapUnit' : IsUnit (θ - f exceptional) := by
    have equal : f (-exceptional) + f 1 * θ = θ - f exceptional := by
      simp only [map_neg, map_one, one_mul]
      ring
    simpa only [equal] using gapUnit
  obtain ⟨gap, gapValue⟩ := gapUnit'
  let numerator := ordinateNumerator (f a) (f B) (f root) (f s) (f v) θ
  let W := numerator * (↑denominator⁻¹ : D)
  let X := f shift + f scale * (↑gap⁻¹ : D)
  let Y := f ordinateScale * W * (↑gap⁻¹ : D) ^ 3
  have inverseImage {E : Type*} [Field E] (h : D →+* E) (u : Dˣ) :
      h (↑u⁻¹ : D) = (h (u : D))⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff ((u.isUnit.map h).ne_zero)).mpr
    rw [← map_mul, Units.inv_mul, map_one]
  have ordinateImage {E : Type*} [Field E] (h : D →+* E) :
      h W = secondOrdinate (h (f a)) (h (f B)) (h (f root))
        (h (f s)) (h (f v)) (h θ) := by
    have imageDenominator :
        h (denominator : D) =
          2 * ordinateDenominator (h (f a)) (h (f root)) (h (f s)) (h (f v)) (h θ) := by
      rw [denominatorValue]
      simp only [H, ordinateDenominator, map_add, map_sub, map_mul, map_pow,
        map_ofNat, map_one]
    have imageNumerator :
        h numerator = ordinateNumerator (h (f a)) (h (f B)) (h (f root))
          (h (f s)) (h (f v)) (h θ) := by
      simp only [numerator, ordinateNumerator, map_add, map_sub, map_neg, map_mul,
        map_pow, map_ofNat, map_one]
    dsimp only [W]
    rw [map_mul, inverseImage, imageDenominator, imageNumerator]
    rw [secondOrdinate, div_eq_mul_inv]
  have coordinateImages {E : Type*} [Field E] (h : D →+* E) :
      h X = h (f shift) + h (f scale) / (h θ - h (f exceptional)) ∧
      h Y = h (f ordinateScale) *
        secondOrdinate (h (f a)) (h (f B)) (h (f root))
          (h (f s)) (h (f v)) (h θ) /
            (h θ - h (f exceptional)) ^ 3 := by
    have imageGap : h (gap : D) = h θ - h (f exceptional) := by
      rw [gapValue, map_sub]
    constructor
    · dsimp only [X]
      rw [map_add, map_mul, inverseImage, imageGap, div_eq_mul_inv]
    · dsimp only [Y]
      rw [map_mul, map_mul, map_pow, inverseImage, imageGap, ordinateImage,
        div_eq_mul_inv, inv_pow]
  let inclusion : D →+* L := (integralClosure R L).val.toRingHom
  obtain ⟨imageX, imageY⟩ := coordinateImages inclusion
  refine ⟨X, Y, imageX, imageY, ?_⟩
  intro evaluation t coefficients rootValue
  obtain ⟨valueX, valueY⟩ := coordinateImages evaluation
  simpa only [coefficients, rootValue] using And.intro valueX valueY

#print axioms correspondence_second_coordinates_integral

end
end BealCM.FiveFibre.ProjectiveCorrespondence
