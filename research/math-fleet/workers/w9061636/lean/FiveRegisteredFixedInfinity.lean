import FiveFixedInfinityBaseChange
import FiveRegisteredPointedUnits

open Polynomial

namespace BealCM.FiveFibre.IntegralTower

noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The actual exceptional root and clustered roots supply every unit
of the fixed-infinity model in the registered coefficient order. -/
theorem registered_fixed_infinity_parameters
    (y k : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    let a := -12 * (y : ℤ_[5])
    let R := BinaryRing a
    let lambda := zetaB a - 1
    let beta := betaB a
    ∃ (s : ℤ_[5]) (r dr : Fin 5 → R) (bi : R) (A : Rˣ) (W : Fin 5 → Rˣ),
      beta * bi = 1 ∧
      sextic (constant a (k : ℤ_[5])) (constant a a) =
        (X - C (constant a s)) * ∏ j : Fin 5, (X - C (r j)) ∧
      (∀ j, (5 : R) ∣ r j - beta * zetaB a ^ j.val) ∧
      (∀ j, lambda * dr j = r j - r 0) ∧
      (A : R) = (r 0 - constant a s) * bi ∧
      (∀ j, (W j : R) = (A : R) + lambda * (dr j * bi)) ∧
      residue a (A : R) = 1 ∧
      (∀ j, residue a (dr j * bi) = (j.val : ZMod 5)) ∧
      residue a (fixedInfinityScale W : R) = 1 ∧
      (fixedInfinityBranch A (fun j => dr j * bi) W).map (residue a) = X ^ 5 - X := by
  let a := -12 * (y : ℤ_[5])
  let R := BinaryRing a
  let lambda := zetaB a - 1
  obtain ⟨s, r, dr, factor, small, clustered, _, differences, reduced, near, _⟩ :=
    registered_full_sextic y k hc
  obtain ⟨bi, A, _, inverse, _, valueA, _, _, _⟩ :=
    registered_pointed_units y hc s r dr small clustered differences reduced
  have residue_inverse : residue a (betaB a) * residue a bi = 1 := by
    simpa only [map_mul, map_one] using congrArg (residue a) inverse
  have redA : residue a (A : R) = 1 := by
    rw [valueA, map_mul, map_sub, clustered, small, sub_zero, residue_inverse]
  have redE (j : Fin 5) : residue a (dr j * bi) = (j.val : ZMod 5) := by
    rw [map_mul, reduced]
    calc
      _ = (residue a (betaB a) * residue a bi) * (j.val : ZMod 5) := by ring
      _ = _ := by rw [residue_inverse, one_mul]
  have redLambda : residue a lambda = 0 := by simp [lambda]
  have unit (j : Fin 5) : IsUnit ((A : R) + lambda * (dr j * bi)) := by
    apply registered_unit_of_residue y hc
    rw [map_add, map_mul, redA, redLambda, zero_mul, add_zero]
    exact one_ne_zero
  choose W values using unit
  obtain ⟨redScale, _, closed⟩ :=
    fixed_infinity_reduction (residue a) lambda A (fun j => dr j * bi) W
      values redA redLambda redE
  exact ⟨s, r, dr, bi, A, W, inverse, factor, near, differences, valueA,
    values, redA, redE, redScale, closed⟩

#print axioms registered_fixed_infinity_parameters

end
end BealCM.FiveFibre.IntegralTower
