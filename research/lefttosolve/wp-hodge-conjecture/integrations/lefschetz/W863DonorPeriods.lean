import Other.AlgebraicTopology.Singular.CoefficientBaseChange

/-! Complex singular cohomology representing complex-valued rational periods. -/

noncomputable section

namespace W863DonorPeriods

open AlgebraicTopology.Singular

-- Match the local restriction-of-scalars instances in the pinned donor module.
local instance (X : TopCat) (j : ℕ) : Module ℚ ((CChains X).homology j) :=
  Module.compHom _ (algebraMap ℚ ℂ)

local instance (X : TopCat) (j : ℕ) : IsScalarTower ℚ ℂ ((CChains X).homology j) :=
  IsScalarTower.of_compHom ℚ ℂ _

/-- The unique complex cohomology class representing a complex-valued rational
functional. The singular homology coefficient map is a base change in every degree. -/
noncomputable def ofFunctional (X : TopCat) (j : ℕ)
    (f : Homology ℚ X j →ₗ[ℚ] ℂ) : Cohomology ℂ X j :=
  (cohomologyEquivDualHomology ℂ X j).symm
    ((qToCHomology_isBaseChange X j).lift f)

/-- Evaluation on a rational homology class recovers the original functional. -/
theorem ofFunctional_apply (X : TopCat) (j : ℕ) (f : Homology ℚ X j →ₗ[ℚ] ℂ)
    (c : Homology ℚ X j) :
    cohomologyEquivDualHomology ℂ X j (ofFunctional X j f) (qToCHomology X j c) = f c := by
  let e := cohomologyEquivDualHomology ℂ X j
  let g := (qToCHomology_isBaseChange X j).lift f
  change e (e.symm g) (qToCHomology X j c) = f c
  calc
    e (e.symm g) (qToCHomology X j c) = g (qToCHomology X j c) :=
      congrArg (fun h => h (qToCHomology X j c)) (e.apply_symm_apply g)
    _ = f c := (qToCHomology_isBaseChange X j).lift_eq f c

/-- Rational homology detects equality of complex singular cohomology classes. -/
theorem eq_of_eval_eq (X : TopCat) (j : ℕ) {a b : Cohomology ℂ X j}
    (h : ∀ c : Homology ℚ X j, cohomologyEquivDualHomology ℂ X j a (qToCHomology X j c) =
      cohomologyEquivDualHomology ℂ X j b (qToCHomology X j c)) : a = b :=
  (cohomologyEquivDualHomology ℂ X j).injective
    ((qToCHomology_isBaseChange X j).algHom_ext _ _ h)

/-- Existence and uniqueness hold for every space, in every degree, without
a finite-dimensionality hypothesis. -/
theorem existsUnique_class (X : TopCat) (j : ℕ) (f : Homology ℚ X j →ₗ[ℚ] ℂ) :
    ∃! a : Cohomology ℂ X j, ∀ c : Homology ℚ X j,
      cohomologyEquivDualHomology ℂ X j a (qToCHomology X j c) = f c := by
  refine ⟨ofFunctional X j f, ofFunctional_apply X j f, ?_⟩
  intro a ha
  exact eq_of_eval_eq X j (fun c => (ha c).trans (ofFunctional_apply X j f c).symm)

end W863DonorPeriods
