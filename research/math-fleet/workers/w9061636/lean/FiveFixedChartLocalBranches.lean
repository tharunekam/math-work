import FiveFixedChartIntegralInverse
import FiveRealCorrespondenceLocalPoints

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower BealCM.RealCorrespondence
noncomputable section

/-- The two complete correspondence branches over an actual integral
fixed-chart point are integral fixed-chart points with the prescribed
closed coordinates. Their original abscissas are distinct and both
avoid the exceptional source branch. -/
theorem fixed_chart_local_correspondence_branches
    {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharP k 5]
    (red : R →+* k) (surjective : Function.Surjective red) [IsLocalHom red]
    (I : Ideal R) (kernel : RingHom.ker red = I) [IsAdicComplete I R]
    (parameter B rho center beta inverse offset fiveFactor uniformizer exceptional : R)
    (chartA chartD : Rˣ) (x y : R)
    (near : center = beta + 5 * offset) (unit : beta * inverse = 1)
    (branch : beta ^ 5 = -12 * B)
    (five : (5 : R) = uniformizer ^ 8 * fiveFactor)
    (uniformizer_nonzero : uniformizer ≠ 0)
    (uniformizer_residue : red uniformizer = 0)
    (parameter_residue : red parameter = 0) (root_residue : red rho = 2)
    (exceptional_residue : red exceptional = 0)
    (redA : red (chartA : R) = 1) (redD : red (chartD : R) = 1) :
    ∃ t v : R,
      IsUnit ((chartA : R) + uniformizer ^ 2 * t) ∧
      (chartD : R) * (chartA : R) * t =
        x * ((chartA : R) + uniformizer ^ 2 * t) ∧
      (chartD : R) ^ 2 * (chartA : R) ^ 5 * v =
        y * ((chartA : R) + uniformizer ^ 2 * t) ^ 3 ∧
      red t = red x ∧ red v = red y ∧
      let s := center + uniformizer ^ 2 * beta * t
      let V := beta ^ 3 * v
      IsUnit s ∧
      ∃ d W X Y : Fin 2 → R,
        Function.Injective (fun i => s + uniformizer ^ 2 * d i) ∧
        (∀ i, correspondence parameter (uniformizer ^ 4 * rho) s
          (uniformizer ^ 5 * V) (s + uniformizer ^ 2 * d i) = 0) ∧
        (∀ i, IsUnit (2 * scaledDenominator parameter rho s V (d i) uniformizer)) ∧
        (∀ i, 2 * ordinateDenominator parameter (uniformizer ^ 4 * rho) s
          (uniformizer ^ 5 * V) (s + uniformizer ^ 2 * d i) *
            (uniformizer ^ 5 * W i) =
          ordinateNumerator parameter B (uniformizer ^ 4 * rho) s
            (uniformizer ^ 5 * V) (s + uniformizer ^ 2 * d i)) ∧
        (∀ i, IsUnit (s + uniformizer ^ 2 * d i - exceptional)) ∧
        (∀ i, IsUnit ((chartA : R) + uniformizer ^ 2 * (t + d i * inverse))) ∧
        (∀ i, (chartD : R) * (chartA : R) * (t + d i * inverse) =
          X i * ((chartA : R) + uniformizer ^ 2 * (t + d i * inverse))) ∧
        (∀ i, (chartD : R) ^ 2 * (chartA : R) ^ 5 * (W i * inverse ^ 3) =
          Y i * ((chartA : R) + uniformizer ^ 2 * (t + d i * inverse)) ^ 3) ∧
        (∀ i, red (X i) = if i = 0 then red x + 2 else red x - 2) ∧
        (∀ i, red (Y i) = -(red y)) := by
  classical
  have lambda_residue : red (uniformizer ^ 2) = 0 := by
    rw [map_pow, uniformizer_residue, zero_pow (by decide)]
  obtain ⟨e, _, denominator_unit, sourceX, sourceY, closedX, closedY⟩ :=
    fixed_chart_integral_inverse red chartA chartD (uniformizer ^ 2) x y
      redA redD lambda_residue
  let t := (chartA : R) * x * (↑e⁻¹ : R)
  let v := (chartD : R) * (chartA : R) * y * (↑e⁻¹ : R) ^ 3
  let s := center + uniformizer ^ 2 * beta * t
  let V := beta ^ 3 * v
  obtain ⟨d, W, injective, relations, hUnits, numerators,
      abscissas, ordinates, _⟩ :=
    local_correspondence_branches red surjective I kernel
      parameter B rho center beta inverse offset t v fiveFactor uniformizer
      near unit branch five uniformizer_residue parameter_residue root_residue
  have beta_residue : red beta ≠ 0 := by
    have inverse_relation : red beta * red inverse = 1 := by
      simpa only [map_mul, map_one] using congrArg red unit
    intro zero
    rw [zero, zero_mul] at inverse_relation
    exact zero_ne_one inverse_relation
  have center_residue : red center = red beta := by
    rw [near, map_add, map_mul, map_ofNat, CharP.cast_eq_zero k 5, zero_mul, add_zero]
  have source_residue : red s = red beta :=
    chosen_center_residue red center beta offset t uniformizer near uniformizer_residue
  have source_unit : IsUnit s := by
    apply (isUnit_map_iff red _).mp
    exact isUnit_iff_ne_zero.mpr (source_residue.trans_ne beta_residue)
  have finite_branch (i : Fin 2) :
      IsUnit (s + uniformizer ^ 2 * d i - exceptional) :=
    (integral_branch_abscissa_units red center beta (uniformizer ^ 2) t (d i) exceptional
      center_residue beta_residue lambda_residue exceptional_residue).2
  have fixed_units (i : Fin 2) :
      IsUnit ((chartA : R) + uniformizer ^ 2 * (t + d i * inverse)) := by
    apply (isUnit_map_iff red _).mp
    rw [map_add, map_mul, redA, lambda_residue, zero_mul, add_zero]
    exact isUnit_one
  have units_for_choice := fixed_units
  choose fixedDenominator fixedValue using units_for_choice
  let X : Fin 2 → R := fun i =>
    (chartD : R) * (chartA : R) * (t + d i * inverse) *
      (↑(fixedDenominator i)⁻¹ : R)
  let Y : Fin 2 → R := fun i =>
    (chartD : R) ^ 2 * (chartA : R) ^ 5 * (W i * inverse ^ 3) *
      (↑(fixedDenominator i)⁻¹ : R) ^ 3
  have closed (i : Fin 2) :
      red (X i) = red (t + d i * inverse) ∧
        red (Y i) = red (W i * inverse ^ 3) :=
    fixed_infinity_coordinate_reduction red chartA chartD (fixedDenominator i)
      (uniformizer ^ 2) (t + d i * inverse) (W i * inverse ^ 3)
        (fixedValue i) redA redD lambda_residue
  refine ⟨t, v, denominator_unit, sourceX, sourceY, closedX, closedY,
    source_unit, d, W, X, Y, ?_, relations, hUnits, numerators,
    finite_branch, fixed_units, ?_, ?_, ?_, ?_⟩
  · intro i j equality
    apply injective
    exact mul_left_cancel₀ (pow_ne_zero 2 uniformizer_nonzero) (add_left_cancel equality)
  · intro i
    change (chartD : R) * (chartA : R) * (t + d i * inverse) =
      ((chartD : R) * (chartA : R) * (t + d i * inverse) *
        (↑(fixedDenominator i)⁻¹ : R)) *
          ((chartA : R) + uniformizer ^ 2 * (t + d i * inverse))
    rw [← fixedValue, mul_assoc, Units.inv_mul, mul_one]
  · intro i
    change (chartD : R) ^ 2 * (chartA : R) ^ 5 * (W i * inverse ^ 3) =
      ((chartD : R) ^ 2 * (chartA : R) ^ 5 * (W i * inverse ^ 3) *
        (↑(fixedDenominator i)⁻¹ : R) ^ 3) *
          ((chartA : R) + uniformizer ^ 2 * (t + d i * inverse)) ^ 3
    rw [← fixedValue, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  · intro i
    rw [(closed i).1, abscissas, closedX]
  · intro i
    rw [(closed i).2, ordinates, closedY]

#print axioms fixed_chart_local_correspondence_branches

end
end BealCM.FiveFibre.ProjectiveCorrespondence
