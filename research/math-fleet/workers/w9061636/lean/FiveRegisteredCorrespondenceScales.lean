import FiveRealCorrespondenceDerivative
import FiveRealSqrtInertia
import FiveRegisteredPointedUnits

namespace BealCM.FiveFibre.IntegralTower
open BealCM.RealCorrespondence
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The actual cyclotomic order supplies the integral quotient of five
by the eighth power of the tame uniformizer. -/
theorem registered_correspondence_scales
    (y : ℤ) (registered : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    let a := -12 * (y : ℤ_[5])
    let R := BinaryRing a
    let z := zetaB a
    let u := eta a
    ∃ (fiveFactor inverse : R),
      betaB a * inverse = 1 ∧
      (5 : R) = u ^ 8 * fiveFactor ∧
      realSqrtFive a = u ^ 4 * (z * (z + 1)) ∧
      residue a (z * (z + 1)) = 2 := by
  let a := -12 * (y : ℤ_[5])
  let R := BinaryRing a
  let z := zetaB a
  let u := eta a
  have unit : IsUnit a := by
    simpa [a] using BealCM.registered_parameter_unit y registered
  obtain ⟨inverse, inverse_value⟩ := inverse_beta a unit
  have cyclotomic : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    have equation := congrArg ((kummerMap a).comp (cycloMap a)) (zeta_sum ℤ_[5])
    simpa only [map_add, map_pow, map_one, map_zero, RingHom.comp_apply] using equation
  let delta := z * (z ^ 2 - z + 1)
  have delta_residue : residue a delta = 1 := by
    simp [delta, z]
  obtain ⟨deltaUnit, delta_value⟩ :=
    registered_unit_of_residue y registered delta (delta_residue.trans_ne one_ne_zero)
  let fiveFactor := -(↑deltaUnit⁻¹ : R)
  have multiplied : (5 : R) * delta = -(u ^ 8) :=
    cyclotomic_five_uniformizer z u cyclotomic (eta_square a)
  have five : (5 : R) = u ^ 8 * fiveFactor := by
    have equality := congrArg (fun t : R => t * (↑deltaUnit⁻¹ : R)) multiplied
    rw [← delta_value, mul_assoc, Units.mul_inv, mul_one] at equality
    dsimp [fiveFactor]
    simpa only [neg_mul, mul_neg] using equality
  have root : realSqrtFive a = u ^ 4 * (z * (z + 1)) := by
    have equality := real_root_tame_uniformizer z u cyclotomic (eta_square a)
    simpa only [realSqrtFive, add_comm, mul_assoc] using equality
  exact ⟨fiveFactor, inverse, inverse_value, five, root,
    real_root_quotient_residue (residue a) z (residue_zeta a)⟩

/-- Every chosen root near the zeroth Kummer radical has the exact
center correction required by the local correspondence construction. -/
theorem chosen_root_center_offset
    {R : Type*} [CommRing R] (center beta : R) (near : (5 : R) ∣ center - beta) :
    ∃ offset : R, center = beta + 5 * offset := by
  obtain ⟨offset, equation⟩ := near
  exact ⟨offset, by linear_combination equation⟩

#print axioms registered_correspondence_scales
#print axioms chosen_root_center_offset

end
end BealCM.FiveFibre.IntegralTower
