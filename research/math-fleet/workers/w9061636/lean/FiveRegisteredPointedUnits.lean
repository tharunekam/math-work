import FiveRegisteredOddChart

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Construct all unit parameters from the same chosen Frey roots. This
keeps the reciprocal chart and the Galois root action on one set of data. -/
theorem registered_pointed_units (y : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (s : ℤ_[5]) (r D : Fin 5 → BinaryRing (-12 * (y : ℤ_[5])))
    (small : residue (-12 * (y : ℤ_[5])) (constant (-12 * (y : ℤ_[5])) s) = 0)
    (clustered : ∀ j, residue _ (r j) = residue _ (betaB (-12 * (y : ℤ_[5]))))
    (differences : ∀ j, (zetaB _ - 1) * D j = r j - r 0)
    (reduced_differences : ∀ j, residue _ (D j) =
      residue _ (betaB (-12 * (y : ℤ_[5]))) * (j.val : ZMod 5)) :
    let a := -12 * (y : ℤ_[5])
    let R := BinaryRing a
    let lambda := zetaB a - 1
    ∃ (bi : R) (A : Rˣ) (V : Fin 4 → Rˣ),
      betaB a * bi = 1 ∧ D 0 = 0 ∧
      (A : R) = (r 0 - constant a s) * bi ∧
      (∀ j, (V j : R) = D j.succ * bi) ∧
      (oddBranch lambda A V).map (residue a) = X ^ 5 - X ∧
      (D 1 * bi) * oddRoots lambda A V 1 = (oddScale A V : R) := by
  let a := -12 * (y : ℤ_[5])
  let R := BinaryRing a
  haveI : IsDomain R := registered_integral_domain y hc
  have unit : IsUnit a := by
    simpa [a] using BealCM.registered_parameter_unit y hc
  obtain ⟨bi, inverse⟩ := inverse_beta a unit
  have inverse_residue := congrArg (residue a) inverse
  simp only [map_mul, map_one] at inverse_residue
  have d0 : D 0 = 0 := by
    have zero := differences 0
    rw [sub_self] at zero
    exact (mul_eq_zero.mp zero).resolve_left
      (sub_ne_zero.mpr (registered_zeta_ne_one y hc))
  have redA : residue a ((r 0 - constant a s) * bi) = 1 := by
    rw [map_mul, map_sub, clustered, small, sub_zero, inverse_residue]
  have redE (j : Fin 5) : residue a (D j * bi) = (j.val : ZMod 5) := by
    rw [map_mul, reduced_differences]
    calc
      _ = (residue a (betaB a) * residue a bi) * (j.val : ZMod 5) := by ring
      _ = _ := by rw [inverse_residue, one_mul]
  obtain ⟨A, valueA⟩ := registered_unit_of_residue y hc
    ((r 0 - constant a s) * bi) (redA.trans_ne one_ne_zero)
  have unitE (j : Fin 4) : IsUnit (D j.succ * bi) :=
    registered_unit_of_residue y hc _ (by rw [redE]; fin_cases j <;> decide)
  choose V valueV using unitE
  have redV (j : Fin 4) : residue a (V j : R) = (j.succ.val : ZMod 5) := by
    rw [valueV, redE]
  obtain ⟨_, _, polynomial⟩ := odd_branch_reduction (residue a) (zetaB a - 1)
    A V (by simp) (by rw [valueA]; exact redA) redV
  refine ⟨bi, A, V, inverse, d0, valueA, valueV, polynomial, ?_⟩
  have d1 : D 1 * bi = (V 0 : R) := (valueV 0).symm
  rw [d1]
  change (V 0 : R) * ((oddScale A V : R) * (↑(V 0)⁻¹ : R)) = _
  calc
    _ = (oddScale A V : R) * ((V 0 : R) * (↑(V 0)⁻¹ : R)) := by ring
    _ = _ := by simp

#print axioms registered_pointed_units
end
end BealCM.FiveFibre.IntegralTower
