import FiveFixedInfinityModel
import FiveReciprocalFunctionEquiv
import FiveDoubleCoverEmbedding

namespace BealCM.FiveFibre.IntegralTower

open GeometricOdd
noncomputable section

/-- The fixed-infinity abscissa is an affine reciprocal coordinate in
the original sextic abscissa. -/
theorem fixed_infinity_original_coordinates
    {K : Type*} [Field K]
    (U V r s lambda beta eta A D : K)
    (inverseBeta : beta ≠ 0) (nonzeroLambda : lambda ≠ 0)
    (nonzeroEta : eta ≠ 0)
    (valueA : A = (r - s) / beta)
    (denominator : U - s ≠ 0) :
    let t := (U - r) / (lambda * beta)
    let v := V / (eta ^ 5 * beta ^ 3)
    let den := A + lambda * t
    den = (U - s) / beta ∧
      D * A * t / den =
        D * A / lambda + (D * A * (s - r) / lambda) / (U - s) ∧
      D ^ 2 * A ^ 5 * v / den ^ 3 =
        (D ^ 2 * A ^ 5 / eta ^ 5) * V / (U - s) ^ 3 := by
  dsimp only
  have den :
      A + lambda * ((U - r) / (lambda * beta)) = (U - s) / beta := by
    rw [valueA]
    field_simp [inverseBeta, nonzeroLambda]
    ring
  refine ⟨den, ?_, ?_⟩
  · rw [den]
    field_simp [inverseBeta, nonzeroLambda, denominator]
    ring
  · rw [den]
    field_simp [inverseBeta, nonzeroEta, denominator]
    ring

theorem affine_reciprocal_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (U : F) (s a b : K) (transcendental : Transcendental K U)
    (nonzeroB : b ≠ 0) :
    Transcendental K
      (algebraMap K F a + algebraMap K F b / (U - algebraMap K F s)) := by
  intro algebraic
  apply reciprocal_abscissa_transcendental U s b transcendental nonzeroB
  have difference := algebraic.sub (isAlgebraic_algebraMap (R := K) a)
  simpa only [add_sub_cancel_left] using difference

/-- A coefficient automorphism fixing the exceptional branch acts
affinely on its new abscissa and by a scalar on its new ordinate. -/
theorem fixed_infinity_semilinear_coordinates
    {K F : Type*} [Field K] [Field F]
    (c : K →+* F) (sigma : K ≃+* K) (Phi : F ≃+* F)
    (constants : ∀ a, Phi (c a) = c (sigma a))
    (U V : F) (fixedU : Phi U = U) (fixedV : Phi V = V)
    (s a b d : K) (fixedS : sigma s = s)
    (nonzeroB : b ≠ 0) (nonzeroD : d ≠ 0) :
    let X := c a + c b / (U - c s)
    let Y := c d * V / (U - c s) ^ 3
    Phi X = c (sigma a) + c (sigma b / b) * (X - c a) ∧
      Phi Y = c (sigma d / d) * Y := by
  have b_ne : c b ≠ 0 := by
    simpa only [map_zero] using c.injective.ne nonzeroB
  have d_ne : c d ≠ 0 := by
    simpa only [map_zero] using c.injective.ne nonzeroD
  dsimp only
  constructor
  · simp only [map_add, map_div₀, map_sub, constants, fixedU, fixedS,
      add_sub_cancel_left]
    have cancel : (c (sigma b) / c b) * c b = c (sigma b) :=
      div_mul_cancel₀ _ b_ne
    calc
      c (sigma a) + c (sigma b) / (U - c s) =
          c (sigma a) + ((c (sigma b) / c b) * c b) / (U - c s) := by rw [cancel]
      _ = c (sigma a) + (c (sigma b) / c b) * (c b / (U - c s)) := by ring
  · simp only [map_mul, map_div₀, map_pow, map_sub, constants, fixedU, fixedV, fixedS]
    have cancel : (c (sigma d) / c d) * c d = c (sigma d) :=
      div_mul_cancel₀ _ d_ne
    calc
      c (sigma d) * V / (U - c s) ^ 3 =
          ((c (sigma d) / c d) * c d) * V / (U - c s) ^ 3 := by rw [cancel]
      _ = (c (sigma d) / c d) * (c d * V / (U - c s) ^ 3) := by ring

#print axioms fixed_infinity_original_coordinates
#print axioms affine_reciprocal_transcendental
#print axioms fixed_infinity_semilinear_coordinates

end
end BealCM.FiveFibre.IntegralTower
