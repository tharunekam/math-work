import FormalConjectures.Other.Rule30
import W51DyadicBlackRun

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

/-- The rightmost consecutive black run in the original singleton at time
2^n−1 contains the complete edge prefix from the adaptive theorem. -/
theorem singleton_black_run (s n j : ℕ)
    (positive : 1≤n) (bounded : n≤W51.RightfulRate.capacity s) (inside : j<2*n+1-s) :
    Rule30.state (2^n-1) ((↑(2^n-1 : ℕ) : ℤ)-j)=true := by
  have step : W51.RightfulSpacetime.Evolves Rule30.state := by intro t i; rfl
  have white (i : ℤ) (hi : 0<i) : Rule30.state 0 i=false := by simp [show i≠0 by omega]
  have black : Rule30.state 0 0=true := by decide
  have seed : (fun k : ℕ => Rule30.state 0 (-(↑(k+1) : ℤ)))=fun _ => false := by
    funext k
    simp [show -(↑(k+1) : ℤ)≠0 by omega]
  have same := W51.RightfulSpacetime.represented step white black (2^n-1) j
  rw [seed] at same
  exact same.symm.trans (W51.DyadicBlackRun.solid s n j positive bounded inside)

#print axioms singleton_black_run
#print axioms singleton_right_return
end W51.CanonicalDyadic
