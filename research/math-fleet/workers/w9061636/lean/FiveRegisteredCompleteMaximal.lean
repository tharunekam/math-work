import FiveCompleteRegisteredBase

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The registered normalized coefficient order supplies the intrinsic
complete DVR and residue-field data used by the finite inertia lift. -/
theorem registered_complete_maximal_order (y : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) :
    let a := -12 * (y : ℤ_[5])
    let A := BinaryRing a
    letI : IsDomain A := registered_integral_domain y hc
    let F := FractionRing A
    let f := algebraMap A F
    let π := (f (betaB a - constant a a)) ^ 2 / (f (eta a)) ^ 3
    let S := Algebra.adjoin A ({π} : Set F)
    ∃ dvr : IsDiscreteValuationRing S, letI := dvr
      IsFractionRing S F ∧ Module.Finite A S ∧
        IsAdicComplete (IsLocalRing.maximalIdeal S) S ∧
        Nonempty ((S ⧸ IsLocalRing.maximalIdeal S) ≃+* ZMod 5) := by
  let a := -12 * (y : ℤ_[5])
  let A := BinaryRing a
  haveI : IsDomain A := registered_integral_domain y hc
  let F := FractionRing A
  let f := algebraMap A F
  let π := (f (betaB a - constant a a)) ^ 2 / (f (eta a)) ^ 3
  let S := Algebra.adjoin A ({π} : Set F)
  let s : S := ⟨π, Algebra.subset_adjoin rfl⟩
  let I := Ideal.span ({s} : Set S)
  obtain ⟨dvr, fraction, finite⟩ := registered_normalized_order y hc
  haveI : IsDiscreteValuationRing S := dvr
  obtain ⟨complete, ⟨residue⟩, _⟩ := registered_complete_inertial_order y hc
  haveI : IsAdicComplete I S := complete
  obtain ⟨at_maximal, residue_maximal⟩ :=
    Normalization.complete_at_maximal_of_prime_residue I residue
  exact ⟨dvr, fraction, finite, at_maximal, residue_maximal⟩

#print axioms registered_complete_maximal_order
end
end BealCM.FiveFibre.IntegralTower
