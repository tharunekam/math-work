namespace OMA.A093811Tail
open Finset

/-- Explicit strict radix cutoff for the actual digit-product sum over positive divisors. -/
theorem strict_from_coefficient_one {n : ℕ} (hn : 9^43 ≤ n) :
    (∑ v∈n.divisors, weight v) < n := by
  apply A093811.DecimalCutoff.coefficient_one (f := fun u => ∑ v∈u.divisors, weight v) _ hn
  intro k u hu
  simpa only [Nat.one_mul] using
    (uniform_earlier (K:=k+2) (n:=u) (by simpa only [show k+2-1=k+1 by omega] using hu))

#print axioms strict_from_coefficient_one
end OMA.A093811Tail
