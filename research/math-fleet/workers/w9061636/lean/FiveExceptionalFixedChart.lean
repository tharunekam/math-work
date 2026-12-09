import FiveExceptionalCorrespondence
import Mathlib.RingTheory.Localization.FractionRing

namespace BealCM.RealCorrespondence

section IntegralChart
variable {R κ F : Type*} [CommRing R] [Field κ] [Field F]

/-- An integral point in the fixed-infinity chart has an integral
original abscissa reducing to the clustered Kummer center. -/
theorem integral_fixed_chart_abscissa
    (red : R →+* κ) [IsLocalHom red] (f : R →+* F)
    (u scale center exceptional : R) (z : F)
    (uniformizer : red u = 0) (scale_unit : red scale ≠ 0)
    (uniformizer_nonzero : f u ≠ 0) (finite_chart : z - f exceptional ≠ 0)
    (integral : ∃ x : R,
      f x = f scale * (z - f center) / ((f u) ^ 2 * (z - f exceptional))) :
    ∃ z₀ : R, f z₀ = z ∧ red z₀ = red center := by
  obtain ⟨x, coordinate⟩ := integral
  have cross : (f u) ^ 2 * f x * (z - f exceptional) =
      f scale * (z - f center) := by
    have equality := (eq_div_iff
      (mul_ne_zero (pow_ne_zero 2 uniformizer_nonzero) finite_chart)).mp coordinate
    calc
      _ = f x * ((f u) ^ 2 * (z - f exceptional)) := by ring
      _ = _ := equality
  let denominator := scale - u ^ 2 * x
  let numerator := scale * center - u ^ 2 * x * exceptional
  have denominator_residue : red denominator = red scale := by
    simp [denominator, uniformizer]
  have denominator_unit : IsUnit denominator := by
    apply (isUnit_map_iff red _).mp
    exact isUnit_iff_ne_zero.mpr (denominator_residue.trans_ne scale_unit)
  obtain ⟨unit, value⟩ := denominator_unit
  let z₀ := numerator * (↑unit⁻¹ : R)
  have integral_product : z₀ * denominator = numerator := by
    rw [← value]
    dsimp [z₀]
    rw [mul_assoc, Units.inv_mul, mul_one]
  have field_product : z * f denominator = f numerator := by
    dsimp [denominator, numerator]
    simp only [map_sub, map_mul, map_pow]
    linear_combination -cross
  have coordinate_image : f z₀ = z := by
    apply mul_right_cancel₀ ((unit.isUnit.map f).ne_zero)
    calc
      f z₀ * f (unit : R) = f numerator := by
        rw [value, ← map_mul, integral_product]
      _ = z * f (unit : R) := by rw [value]; exact field_product.symm
  have residue_image : red z₀ = red center := by
    apply mul_right_cancel₀ scale_unit
    calc
      red z₀ * red scale = red scale * red center := by
        simpa [denominator, numerator, uniformizer] using congrArg red integral_product
      _ = red center * red scale := mul_comm _ _
  exact ⟨z₀, coordinate_image, residue_image⟩

end IntegralChart

section Exceptional
variable {R κ F : Type*} [CommRing R] [IsDomain R]
  [Field κ] [CharP κ 5] [Field F]

/-- Every second point over the actual exceptional first point lies
outside the integral fixed-infinity chart. Its closed image is infinity. -/
theorem exceptional_fixed_chart_nonintegral
    (red : R →+* κ) [IsLocalHom red] (f : R →+* F)
    (embedding : Function.Injective f)
    (k rho e fiveFactor u scale center : R) (z : F)
    (five : (5 : R) = u ^ 8 * fiveFactor)
    (uniformizer_nonzero : u ≠ 0) (five_factor_nonzero : fiveFactor ≠ 0)
    (parameter_nonzero : k ≠ 0)
    (uniformizer : red u = 0) (real_root : red rho = 2)
    (scale_unit : red scale ≠ 0) (center_unit : red center ≠ 0)
    (finite_chart : z - f (125 * k ^ 2 * e) ≠ 0)
    (relation :
      correspondence (f (5 * k)) (f (u ^ 4 * rho)) (f (125 * k ^ 2 * e)) 0 z = 0) :
    ¬ ∃ x : R, f x = f scale * (z - f center) /
      ((f u) ^ 2 * (z - f (125 * k ^ 2 * e))) := by
  intro integral
  have image_nonzero : f u ≠ 0 := by
    simpa only [map_zero] using embedding.ne uniformizer_nonzero
  obtain ⟨z₀, coordinate, residue⟩ := integral_fixed_chart_abscissa
    red f u scale center (125 * k ^ 2 * e) z uniformizer scale_unit
      image_nonzero finite_chart integral
  have integral_relation :
      correspondence (5 * k) (u ^ 4 * rho) (125 * k ^ 2 * e) 0 z₀ = 0 := by
    apply embedding
    simpa [correspondence, map_ofNat, coordinate] using relation
  have zero := exceptional_integral_abscissa_residue
    red k rho e fiveFactor u z₀ five uniformizer_nonzero five_factor_nonzero
      parameter_nonzero uniformizer real_root integral_relation
  exact center_unit (residue.symm.trans zero)

end Exceptional

#print axioms integral_fixed_chart_abscissa
#print axioms exceptional_fixed_chart_nonintegral

end BealCM.RealCorrespondence
