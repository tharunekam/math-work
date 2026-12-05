namespace OMA.A093811Tail
open Finset

/-- Explicit strict radix cutoff obtained from the all-width five-sixths bound. -/
theorem strict_from_five_sixths {n : ℕ} (hn : 1108566220607594424870624076547874732008 ≤ n) :
    (∑ v∈n.divisors, weight v) < n := by
  apply A093811.DecimalCutoff.five_sixths (f := fun u => ∑ v∈u.divisors, weight v) _ hn
  intro k u hu
  exact sharp_earlier (K:=k+2) (n:=u) (by simpa only [show k+2-1=k+1 by omega] using hu)

#print axioms strict_from_five_sixths
end OMA.A093811Tail
