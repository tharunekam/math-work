import FiveRealCorrespondenceLocalOrdinates

open Polynomial

namespace BealCM.RealCorrespondence

section Field
variable {R K : Type*} [CommRing R] [Field K]

/-- The integral ordinate is the exact rational second projection. -/
theorem mapped_integral_second_ordinate
    (f : R →+* K) (A B rho s V d fiveFactor derivativeFactor u : R)
    (denominator : Rˣ)
    (value : (denominator : R) = 2 * scaledDenominator A rho s V d u)
    (five : (5 : R) = u ^ 8 * fiveFactor)
    (derivative : 3 * s ^ 5 + 15 * A * s ^ 2 + 6 * B = u ^ 8 * derivativeFactor)
    (uniformizer : f u ≠ 0) :
    secondOrdinate (f A) (f B) ((f u) ^ 4 * f rho) (f s)
        ((f u) ^ 5 * f V) (f s + (f u) ^ 2 * f d) =
      (f u) ^ 5 *
        f (integralSecondOrdinate A rho s V d fiveFactor derivativeFactor u denominator) := by
  let H := ordinateDenominator A (u ^ 4 * rho) s (u ^ 5 * V) (s + u ^ 2 * d)
  let M := ordinateNumerator A B (u ^ 4 * rho) s (u ^ 5 * V) (s + u ^ 2 * d)
  let W := integralSecondOrdinate A rho s V d fiveFactor derivativeFactor u denominator
  have denominator_formula : 2 * f H = (f u) ^ 2 * f (denominator : R) := by
    dsimp [H]
    rw [denominator_scaled_identity, map_mul, map_pow, value, map_mul, map_ofNat]
    ring
  have denominator_nonzero : 2 * f H ≠ 0 := by
    rw [denominator_formula]
    exact mul_ne_zero (pow_ne_zero 2 uniformizer) ((denominator.isUnit.map f).ne_zero)
  have numerator : 2 * f H * ((f u) ^ 5 * f W) = f M := by
    simpa only [map_mul, map_pow, map_ofNat] using
      congrArg f (integral_second_ordinate_numerator
        A B rho s V d fiveFactor derivativeFactor u denominator value five derivative)
  have quotient : f M / (2 * f H) = (f u) ^ 5 * f W := by
    apply (div_eq_iff denominator_nonzero).mpr
    calc
      f M = 2 * f H * ((f u) ^ 5 * f W) := numerator.symm
      _ = ((f u) ^ 5 * f W) * (2 * f H) := by ring
  simpa [secondOrdinate, M, H, W, ordinateNumerator, ordinateDenominator, map_ofNat]
    using quotient

end Field

section Complete
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharP k 5]

/-- The two actual local branches share the chosen Frey center and have
the two prescribed closed points, including their integral ordinates. -/
theorem local_correspondence_branches
    (red : R →+* k) (surjective : Function.Surjective red) [IsLocalHom red]
    (I : Ideal R) (kernel : RingHom.ker red = I) [IsAdicComplete I R]
    (A B rho center beta inverse offset x v fiveFactor u : R)
    (near : center = beta + 5 * offset) (unit : beta * inverse = 1)
    (branch : beta ^ 5 = -12 * B) (five : (5 : R) = u ^ 8 * fiveFactor)
    (uniformizer : red u = 0) (parameter : red A = 0) (root : red rho = 2) :
    let s := center + u ^ 2 * beta * x
    let V := beta ^ 3 * v
    ∃ (d W : Fin 2 → R), Function.Injective d ∧
      (∀ i, correspondence A (u ^ 4 * rho) s (u ^ 5 * V) (s + u ^ 2 * d i) = 0) ∧
      (∀ i, IsUnit (2 * scaledDenominator A rho s V (d i) u)) ∧
      (∀ i, 2 * ordinateDenominator A (u ^ 4 * rho) s (u ^ 5 * V)
        (s + u ^ 2 * d i) * (u ^ 5 * W i) =
          ordinateNumerator A B (u ^ 4 * rho) s (u ^ 5 * V) (s + u ^ 2 * d i)) ∧
      (∀ i, red (x + d i * inverse) =
        if i = 0 then red x + 2 else red x - 2) ∧
      (∀ i, red (W i * inverse ^ 3) = -(red v)) ∧
      scaledCorrespondencePolynomial A rho s V fiveFactor u =
        C (4 * s ^ 2) * Finset.univ.prod (fun i : Fin 2 => X - C (d i)) := by
  classical
  let s := center + u ^ 2 * beta * x
  let V := beta ^ 3 * v
  let derivativeFactor := freyDerivativeFactor A B beta
    (x + u ^ 6 * fiveFactor * offset * inverse) fiveFactor u
  have inverse_residue : red beta * red inverse = 1 := by
    simpa only [map_mul, map_one] using congrArg red unit
  have center_residue : red s = red beta :=
    chosen_center_residue red center beta offset x u near uniformizer
  have abscissa : red s ≠ 0 := by
    rw [center_residue]
    intro zero
    rw [zero, zero_mul] at inverse_residue
    exact zero_ne_one inverse_residue
  obtain ⟨leading, d, leading_value, residues, injective, relations, factorization⟩ :=
    scaled_correspondence_splits red surjective I kernel A rho s V fiveFactor u
      uniformizer parameter root abscissa
  have denominator_units (i : Fin 2) :
      IsUnit (2 * scaledDenominator A rho s V (d i) u) :=
    scaled_root_denominator_unit red A rho s V (d i) fiveFactor u
      uniformizer parameter root abscissa (relations i)
  have units_for_choice := denominator_units
  choose denominator denominator_value using units_for_choice
  let W : Fin 2 → R := fun i =>
    integralSecondOrdinate A rho s V (d i) fiveFactor derivativeFactor u (denominator i)
  have derivative : 3 * s ^ 5 + 15 * A * s ^ 2 + 6 * B = u ^ 8 * derivativeFactor :=
    chosen_center_derivative A B center beta inverse offset x fiveFactor u
      near unit branch five
  refine ⟨d, W, injective, ?_, denominator_units, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [correspondence_scaled_identity A rho s V (d i) fiveFactor u five,
      relations i, mul_zero]
  · intro i
    exact integral_second_ordinate_numerator
      A B rho s V (d i) fiveFactor derivativeFactor u (denominator i)
        (denominator_value i) five derivative
  · intro i
    have residue := residues i
    rw [center_residue] at residue
    by_cases zero : i = 0
    · rw [if_pos zero] at residue ⊢
      rw [map_add, map_mul, residue]
      calc
        _ = red x + 2 * (red beta * red inverse) := by ring
        _ = _ := by rw [inverse_residue, mul_one]
    · rw [if_neg zero] at residue ⊢
      rw [map_add, map_mul, residue]
      calc
        _ = red x - 2 * (red beta * red inverse) := by ring
        _ = _ := by rw [inverse_residue, mul_one]
  · intro i
    have ordinate : red (W i) = -(red V) :=
      integral_second_ordinate_residue red A rho s V (d i) fiveFactor derivativeFactor u
        (denominator i) uniformizer
    rw [map_mul, map_pow, ordinate]
    dsimp [V]
    rw [map_mul, map_pow]
    calc
      _ = -(red v) * (red beta * red inverse) ^ 3 := by ring
      _ = _ := by rw [inverse_residue, one_pow, mul_one]

  · rw [← leading_value]
    exact factorization

end Complete

#print axioms mapped_integral_second_ordinate
#print axioms local_correspondence_branches

end BealCM.RealCorrespondence
