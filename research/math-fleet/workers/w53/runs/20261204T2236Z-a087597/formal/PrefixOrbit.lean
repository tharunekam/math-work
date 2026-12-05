import OMAStatements.S_oeis_a087597

namespace A087597.PrefixOrbit

/-- Two remainder representatives in the same half-open prefix interval
    have span strictly less than the denominator divided by the radix scale. -/
theorem prefix_span (r s w A D : ℕ) (hrs : r ≤ s)
    (hlo : w*D ≤ r*A) (hhi : s*A < (w+1)*D) :
    (s-r)*A < D := by
  have heq : (s-r)+r = s := Nat.sub_add_cancel hrs
  have hm := congrArg (fun x : ℕ => x*A) heq
  rw [Nat.add_mul] at hm
  rw [Nat.add_mul, Nat.one_mul] at hhi
  omega

/-- At a decimal prefix scale at least the denominator, distinct ordered
    remainders cannot share a prefix. -/
theorem no_two_in_prefix (r s w A D : ℕ) (hDA : D ≤ A)
    (hrs : r < s) (hlo : w*D ≤ r*A) (hhi : s*A < (w+1)*D) :
    False := by
  have hspan := prefix_span r s w A D (Nat.le_of_lt hrs) hlo hhi
  have hpos : 1 ≤ s-r := by omega
  have hm := Nat.mul_le_mul_right A hpos
  rw [Nat.one_mul] at hm
  omega

end A087597.PrefixOrbit

#print axioms A087597.PrefixOrbit.prefix_span
#print axioms A087597.PrefixOrbit.no_two_in_prefix
