import FiveRegisteredFractionField
import FiveRegisteredCompleteMaximal
import FiveNormalizedInertiaAction

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The registered radical field, normalized complete order, prime
residue, and both coefficient automorphisms occur on the same objects. -/
theorem registered_complete_coefficient_data (y : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (i : ℤ_[5]) (hi : i ^ 2 = -1) :
    let a := -12 * (y : ℤ_[5])
    let A := BinaryRing a
    letI : IsDomain A := registered_integral_domain y hc
    let F := FractionRing A
    letI : Algebra ℤ_[5] F :=
      ((algebraMap A F).comp (algebraMap ℤ_[5] A)).toAlgebra
    let f := algebraMap A F
    let π := (f (betaB a - constant a a)) ^ 2 / (f (eta a)) ^ 3
    let S := Algebra.adjoin A ({π} : Set F)
    ∃ groundAlgebra : Algebra ℚ_[5] F, letI := groundAlgebra
      IsScalarTower ℤ_[5] ℚ_[5] F ∧ FiniteDimensional ℚ_[5] F ∧
      ∃ dvr : IsDiscreteValuationRing S, letI := dvr
        IsFractionRing S F ∧ Module.Finite A S ∧
        IsAdicComplete (IsLocalRing.maximalIdeal S) S ∧
        Nonempty ((S ⧸ IsLocalRing.maximalIdeal S) ≃+* ZMod 5) ∧
        ∃ T Q : S ≃+* S, T * Q * T = Q ∧
          (∀ x : A, T (algebraMap A S x) = algebraMap A S (binaryWild a x)) ∧
          (∀ x : A, Q (algebraMap A S x) = algebraMap A S (binaryTame a i hi x)) := by
  let a := -12 * (y : ℤ_[5])
  let A := BinaryRing a
  haveI : IsDomain A := registered_integral_domain y hc
  let F := FractionRing A
  letI : Algebra ℤ_[5] F :=
    ((algebraMap A F).comp (algebraMap ℤ_[5] A)).toAlgebra
  let f := algebraMap A F
  let π := (f (betaB a - constant a a)) ^ 2 / (f (eta a)) ^ 3
  let S := Algebra.adjoin A ({π} : Set F)
  obtain ⟨groundAlgebra, tower, finite⟩ := registered_fraction_field_data y hc
  letI : Algebra ℚ_[5] F := groundAlgebra
  obtain ⟨dvr, fraction, finiteModule, complete, residue⟩ :=
    registered_complete_maximal_order y hc
  haveI : IsDiscreteValuationRing S := dvr
  obtain ⟨_, T, Q, reversal, wild, tame⟩ := registered_normalization_action y hc i hi
  exact ⟨groundAlgebra, tower, finite, dvr, fraction, finiteModule, complete, residue,
    T, Q, reversal, wild, tame⟩

#print axioms registered_complete_coefficient_data
end
end BealCM.FiveFibre.IntegralTower
