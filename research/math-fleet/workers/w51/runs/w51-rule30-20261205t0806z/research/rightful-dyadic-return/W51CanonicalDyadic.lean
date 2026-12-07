import FormalConjectures.Other.Rule30
import W51RightfulRate

namespace W51.CanonicalDyadic

/-- The exact `Rule30.state` of the registered upstream problem, sampled
on moving sites counted inward from its rightmost black cell. -/
theorem singleton_right_return (s n t j : ℕ)
    (positive : 1≤n) (bounded : n≤W51.RightfulRate.capacity s) (inside : j<2*n+1-s) :
    Rule30.state (t+2^n) ((↑(t+2^n) : ℤ)-j)=Rule30.state t ((t : ℤ)-j) := by
  apply W51.RightfulRate.adaptive_physical (S:=Rule30.state) _ _ _ s n t j positive bounded inside
  · intro time i
    rfl
  · intro i right
    simp [show i≠0 by omega]
  · decide

#print axioms singleton_right_return
end W51.CanonicalDyadic
