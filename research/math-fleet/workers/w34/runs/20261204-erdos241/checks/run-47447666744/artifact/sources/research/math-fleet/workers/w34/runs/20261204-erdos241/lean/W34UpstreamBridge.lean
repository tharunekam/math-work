import FormalConjectures.ErdosProblems.«241»
import W34Maximum

/-!
# Bridge to the pinned Erdős 241 definition

This module identifies the upstream maximum with the research definition and
transfers the elementary finite support bound. It does not use the admitted
upstream conjecture statements.
-/

namespace W34UpstreamBridge

/-- The pinned upstream maximum is definitionally the checked finite-set maximum. -/
theorem f_eq_maxCard (N r : ℕ) :
    Erdos241.f N r = W34Maximum.maxCard N r := by
  rfl

theorem elementary_f_bound (N : ℕ) :
    Erdos241.f N 3 ^ 2 * (Erdos241.f N 3 - 1) / 2 +
      Erdos241.f N 3 ≤ 3 * N - 2 := by
  simpa only [f_eq_maxCard] using W34Maximum.elementary_maxCard_bound N

end W34UpstreamBridge
