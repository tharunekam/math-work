import Mathlib

namespace W101.PrefixCongruences

/-- For n=4j-1 the quarter of the unscaled area satisfies
3T = 16j³-j. The other normalized boards have even side. -/
theorem odd_prefix_mod_four (j T a b : ℕ)
    (area : 3*T + j = 16*j^3)
    (boards : T = a^2 + 4*b) : j % 4 = 0 ∨ j % 4 = 1 := by
  have hm := congrArg (fun n : ℕ => n % 4) area
  have hz : (16*j^3) % 4 = 0 := by omega
  change (3*T+j) % 4 = (16*j^3) % 4 at hm
  rw [hz] at hm
  have sq : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod]
    have hc : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> simp [h]
  omega

/-- If the square sides in the original boards are multiples of 4, then
the number of odd indices in the complete pairs must be even. -/
theorem even_prefix_mod_four (m odds z : ℕ)
    (count : odds = (m+1)/2) (evenCount : odds=2*z) :
    m % 4 = 0 ∨ m % 4 = 3 := by omega

/-- For distinct positive scales two signed indicator differences can
cancel only when both vanish. -/
theorem two_scale_indicators (j k : ℤ) (hj : 0 < j) (hk : 0 < k) (hne : j ≠ k)
    (a b c d : Bool)
    (balanced : ((if a then j else 0) - (if b then j else 0)) +
      ((if c then k else 0) - (if d then k else 0)) = 0) : a=b ∧ c=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all <;> omega

#print axioms two_scale_indicators
#print axioms odd_prefix_mod_four
#print axioms even_prefix_mod_four

end W101.PrefixCongruences
