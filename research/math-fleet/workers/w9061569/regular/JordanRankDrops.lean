import Mathlib

namespace Erdos552

/-- A pair of successive equal odd sums cannot be formed by four
    nonincreasing nonnegative half-rank drops. -/
theorem paired_rank_drops_no_equal_odd (a b c d t : ℕ)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hleft : a + b = 2*t+1) (hright : c + d = 2*t+1) : False := by
  omega

/-- Direct rank-profile obstruction; the ranks are those of successive
    powers of an alternating self-adjoint nilpotent operator. -/
theorem even_rank_drops_no_repeated_two_mod_four
    (r0 r1 r2 r3 r4 t a b c d : ℕ)
    (h0 : r0 = r1 + 2*a) (h1 : r1 = r2 + 2*b)
    (h2 : r2 = r3 + 2*c) (h3 : r3 = r4 + 2*d)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hleft : r0 = r2 + 4*t+2) (hright : r2 = r4 + 4*t+2) : False := by
  omega

/-- The greedy split of two consecutive half-drops is nonincreasing
    unless they are equal and odd. -/
theorem rank_drop_greedy_split (m n : ℕ) (hle : n ≤ m)
    (h : n < m ∨ m % 2 = 0) : (n+1)/2 ≤ m/2 := by
  omega

end Erdos552

#print axioms Erdos552.paired_rank_drops_no_equal_odd
#print axioms Erdos552.even_rank_drops_no_repeated_two_mod_four
#print axioms Erdos552.rank_drop_greedy_split
