import FiveFixedInfinityCoordinates

open Polynomial

namespace BealCM.RealCorrespondence

open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

/-- The actual fixed-infinity coordinates give a coefficient-preserving
isomorphism of the two function fields. Transcendence follows from the
explicit inverse rational coordinate. -/
theorem fixed_infinity_curve_function_equiv
    {K : Type*} [Field K]
    (P Q : K[X]) [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)]
    (r s lambda beta eta A D : K)
    (nonzeroLambda : lambda ≠ 0) (nonzeroBeta : beta ≠ 0)
    (nonzeroEta : eta ≠ 0) (nonzeroA : A ≠ 0) (nonzeroD : D ≠ 0)
    (valueA : A = (r - s) / beta) :
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := g.comp (scalar P)
    letI : Algebra K F := c.toAlgebra
    let U := g (xcoord P)
    let W := g (ycoord P)
    let t := (U - c r) / (c lambda * c beta)
    let v := W / (c eta ^ 5 * c beta ^ 3)
    let den := c A + c lambda * t
    let X := c D * c A * t / den
    let Y := c D ^ 2 * c A ^ 5 * v / den ^ 3
    Y ^ 2 = aeval X Q →
    ∃ e : FractionRing (doubleCover Q) ≃+* F,
      (∀ a : K, e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q))
        (scalar Q a)) = c a) ∧
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (xcoord Q)) = X ∧
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (ycoord Q)) = Y := by
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let c := g.comp (scalar P)
  let : Algebra K F := c.toAlgebra
  let U := g (xcoord P)
  let W := g (ycoord P)
  let t := (U - c r) / (c lambda * c beta)
  let v := W / (c eta ^ 5 * c beta ^ 3)
  let den := c A + c lambda * t
  let X := c D * c A * t / den
  let Y := c D ^ 2 * c A ^ 5 * v / den ^ 3
  intro point
  have scaleLambda : c lambda ≠ 0 := by
    simpa only [map_zero] using c.injective.ne nonzeroLambda
  have scaleBeta : c beta ≠ 0 := by
    simpa only [map_zero] using c.injective.ne nonzeroBeta
  have scaleEta : c eta ≠ 0 := by
    simpa only [map_zero] using c.injective.ne nonzeroEta
  have coefficientA : c A = (c r - c s) / c beta := by
    simpa only [map_sub, map_div₀] using congrArg c valueA
  obtain ⟨_, originalX, originalY⟩ :=
    fixed_infinity_original_coordinates U W (c r) (c s) (c lambda) (c beta)
      (c eta) (c A) (c D) scaleBeta scaleLambda scaleEta coefficientA
      (fraction_abscissa_sub_scalar_ne_zero P s)
  let shift := D * A / lambda
  let slope := D * A * (s - r) / lambda
  let ordinateScale := D ^ 2 * A ^ 5 / eta ^ 5
  have Xformula : X = c shift + c slope / (U - c s) := by
    simpa only [shift, slope, map_div₀, map_mul, map_sub] using originalX
  have Yformula : Y = c ordinateScale * W / (U - c s) ^ 3 := by
    simpa only [ordinateScale, map_div₀, map_mul, map_pow] using originalY
  have distinct : r - s ≠ 0 := by
    intro zero
    apply nonzeroA
    rw [valueA, zero, zero_div]
  have opposite : s - r ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp distinct).symm
  have nonzeroSlope : slope ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero nonzeroD nonzeroA) opposite) nonzeroLambda
  have nonzeroOrdinate : ordinateScale ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 nonzeroD) (pow_ne_zero 5 nonzeroA))
      (pow_ne_zero 5 nonzeroEta)
  have transcendental : Transcendental K X := by
    rw [Xformula]
    exact affine_reciprocal_transcendental U s shift slope
      (fraction_abscissa_transcendental P) nonzeroSlope
  obtain ⟨e, constants, abscissa, ordinate⟩ :=
    affine_reciprocal_curve_function_equiv P Q s shift slope ordinateScale
      nonzeroSlope nonzeroOrdinate
      (by rw [← Xformula, ← Yformula]; exact point)
      (by rw [← Xformula]; exact transcendental)
  exact ⟨e, constants, abscissa.trans Xformula.symm, ordinate.trans Yformula.symm⟩

#print axioms fixed_infinity_curve_function_equiv

end
end BealCM.RealCorrespondence
