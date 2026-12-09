import FiveRegisteredUniformizer
import FiveNormalizationResidue
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A local extension of the registered prime-residue order has an
actual residue field of characteristic five. -/
theorem extension_residue_characteristic
    {S B : Type*} [CommRing S] [IsLocalRing S] [CommRing B] [IsLocalRing B]
    (f : S →+* B) [IsLocalHom f]
    (e : (S ⧸ IsLocalRing.maximalIdeal S) ≃+* ZMod 5) :
    CharP (IsLocalRing.ResidueField B) 5 := by
  let embedding : ZMod 5 →+* IsLocalRing.ResidueField B :=
    (IsLocalRing.ResidueField.map f).comp e.symm.toRingHom
  exact charP_of_injective_ringHom embedding.injective 5

/-- Every map from the registered radical order to a characteristic-five
field is the canonical scalar extension of its specified F5 reduction.
The two radical power equations force this equality on all generators. -/
theorem registered_map_to_characteristic_five (y : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    {k : Type*} [Field k] [CharP k 5]
    (g : BinaryRing (-12 * (y : ℤ_[5])) →+* k) :
    g = (primeScalar (CharP.cast_eq_zero k 5)).comp (residue (-12 * (y : ℤ_[5]))) := by
  let a := -12 * (y : ℤ_[5])
  have five : (5 : k) = 0 := CharP.cast_eq_zero k 5
  obtain ⟨u, v, beta_power, eta_power⟩ := registered_radical_units y hc
  have beta_zero : g (betaB a - constant a a) = 0 := by
    apply pow_eq_zero (n := 5)
    simpa only [map_pow, map_mul, map_ofNat, five, zero_mul] using
      congrArg g beta_power
  have eta_zero : g (eta a) = 0 := by
    apply pow_eq_zero (n := 8)
    simpa only [map_pow, map_mul, map_ofNat, five, zero_mul] using
      congrArg g eta_power
  exact binary_scalar_image a g five beta_zero eta_zero

/-- The odd integral model reduces to X5-X after every actual extension
of the registered order to a characteristic-five residue field. -/
theorem registered_odd_reduction (y : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    {B k : Type*} [CommRing B] [Field k] [CharP k 5]
    (j : BinaryRing (-12 * (y : ℤ_[5])) →+* B) (red : B →+* k)
    (P : (BinaryRing (-12 * (y : ℤ_[5])))[X])
    (closed : P.map (residue (-12 * (y : ℤ_[5]))) = X ^ 5 - X) :
    (P.map j).map red = X ^ 5 - X := by
  have factor := registered_map_to_characteristic_five y hc (red.comp j)
  rw [Polynomial.map_map, factor, ← Polynomial.map_map, closed]
  simp

#print axioms extension_residue_characteristic
#print axioms registered_map_to_characteristic_five
#print axioms registered_odd_reduction
end
end BealCM.FiveFibre.IntegralTower
