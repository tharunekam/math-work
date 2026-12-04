import DyadicRatio1To2
import DyadicRatio1To3
import DyadicRatio1To4
import DyadicRatio1To6
import DyadicRatio1To12
import DyadicRatio2To3
import DyadicRatio3To4

/-! Bounded-denominator instance of Erdős 677 for length five. -/
namespace JSP550Verified
open Finset JSP550Dyadic JSP550Collision

/-- Equal-length disjoint five-term intervals have different LCMs whenever
the reduced denominator of their center ratio is at most 10^60. The two
starts and their common center factor have no separately imposed bound. -/
theorem disjoint_five_denominator_60 {n m : ℕ} (hsep : n+5 ≤ m)
    (hden : (n+3)/((n+3).gcd (m+3)) ≤ 10^60) :
    lcmInterval m 5 ≠ lcmInterval n 5 := by
  apply disjoint_of_covers (H := 10^60) _ hsep hden
  intro r hr
  rcases hr with h|h|h|h|h|h|h <;> subst r
  · exact DyadicRatio1To2.certificate
  · exact DyadicRatio1To3.certificate
  · exact DyadicRatio1To4.certificate
  · exact DyadicRatio1To6.certificate
  · exact DyadicRatio1To12.certificate
  · exact DyadicRatio2To3.certificate
  · exact DyadicRatio3To4.certificate

/-- In particular, the later interval can start arbitrarily far out when
the earlier center is at most 10^60. -/
theorem disjoint_five_of_early_center {n m : ℕ} (hsep : n+5 ≤ m)
    (hx : n+3 ≤ 10^60) : lcmInterval m 5 ≠ lcmInterval n 5 :=
  disjoint_five_denominator_60 hsep ((Nat.div_le_self _ _).trans hx)

#print axioms disjoint_five_denominator_60
#print axioms disjoint_five_of_early_center
end JSP550Verified
