import BSDResearch.RegisteredPeriodSign
import BSDResearch.RegisteredRealPeriod
import BSDResearch.ComplexPeriodIntegral

/-!
# Strict positivity of the registered number-field BSD period

The period factorization is definitionally the one in the pinned WP statement.
The finite ideal and denominator are positive without a finite-support assumption.
The real integral uses Tau Ceti's credited `realPeriod_pos` and its literal
whole-line Bochner comparison. W147's complex-place result supplies the Bochner
integral for the doubled complex place. This proof applies to every number
field and every elliptic Weierstrass curve over it.
-/

namespace OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign

open WeierstrassCurve NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem archimedeanFactor_pos (E : WeierstrassCurve K) [E.IsElliptic]
    (v : InfinitePlace K) : 0 < archimedeanFactor E v := by
  by_cases h : v.IsReal
  · simpa only [archimedeanFactor, dif_pos h] using
      (E.map (InfinitePlace.embedding_of_isReal h)).registered_real_factor_pos
  · simpa only [archimedeanFactor, dif_neg h] using
      BSDResearch.ComplexPeriod.complex_period_pos (E.map v.embedding)

/-- The entire registered real period, including its finite-place correction, is positive. -/
theorem period_pos (E : WeierstrassCurve K) [E.IsElliptic] : 0 < period E :=
  (period_pos_iff E).mpr (archimedeanFactor_pos E)

end OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign

#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign.archimedeanFactor_pos
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPeriodSign.period_pos
