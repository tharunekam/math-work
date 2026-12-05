import Mathlib

/-! A degree bound for the slope parameter in the rich-shift character sum. -/

namespace W65.SlopeFiber

open Polynomial

variable {K : Type*} [Field K]

/-- The fourth power of the normalized intercept satisfies a polynomial identity. -/
theorem intercept_identity (z v : K) (hv : v ≠ 0) (h : v^4 = z*(z+1)) :
    ((z+1)/v^5)^4 * z^5 * (z+1) = 1 := by
  have hp : v^20 = (z*(z+1))^5 := by
    rw [← h]
    ring
  rw [div_pow]
  field_simp
  linear_combination -hp

/-- No more than twelve distinct field elements can produce one normalized slope value. -/
theorem slope_fiber_card_le (u : K) (S : Finset K)
    (eqn : ∀ x ∈ S, u^4*(x^2+x)^5*(x^2+x+1) = 1) : S.card ≤ 12 := by
  classical
  let p : Polynomial K := C (u^4)*(X^2+X)^5*(X^2+X+1)-1
  have hn : p ≠ 0 := by
    intro h
    have bad := congrArg (Polynomial.eval (0 : K)) h
    simpa [p] using bad
  have hd : p.natDegree ≤ 12 := by
    dsimp [p]
    compute_degree!
  apply le_trans (Polynomial.card_le_degree_of_subset_roots (p := p) (Z := S) ?_) hd
  intro x hx
  apply (Polynomial.mem_roots hn).mpr
  change p.eval x = 0
  simpa [p] using sub_eq_zero.mpr (eqn x hx)

#print axioms intercept_identity
#print axioms slope_fiber_card_le

end W65.SlopeFiber
