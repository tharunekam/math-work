import W844ClosedAbsoluteBounds
import W844Rank94
import W844Rank590
import W844Rank10425
import W844LocalExclusions

/-!
# Eight absolute prime counts and 82 finite rank exclusions

The first three counts use the existing canonical certificates of @eltociear,
@VestigeClub and @i-kacba and the contributors credited in those sources.
@VestigeClub supplied the local intervals and the two registered implications.
The five remaining exact counts use @tushargupta-hy's sieve and W844's finite
certificates for the endpoint reductions. The counterexample is due to
Khai-Hoan Nguyen-Dang.
-/

namespace W844AbsoluteBounds

/-- The eight exact absolute prime counts used for the exclusion intervals. -/
theorem eight_counts :
    Nat.primeCounting 94085731 = 5439846 ∧
    Nat.primeCounting 590237761 = 30841326 ∧
    Nat.primeCounting 10425579253 = 473516370 ∧
    Nat.primeCounting 28006150079 = 1217243858 ∧
    Nat.primeCounting 204778727327 = 8190661670 ∧
    Nat.primeCounting 555157672301 = 21351698638 ∧
    Nat.primeCounting 11092009835083 = 382482495196 ∧
    Nat.primeCounting 30110134441897 = 1003670521508 :=
  ⟨W844Rank94.RankWheel94.first_anchor,
    W844Rank590.CompactRank590Wheel.exact_count,
    W844Rank10425.CompactRank10425Wheel.exact_count, exact_counts⟩

theorem all_bounds : OMA.R_OeisA247824_conjecture_2_R2_H4_R1.H1 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.main
    W844Rank94.result W844Rank590.result W844Rank10425.result complete

/-- All the original rank exclusions in the registered counterexample reduction. -/
theorem all_exclusions : OMA.R_OeisA247824_conjecture_2_R2.H4 :=
  OMA.R_OeisA247824_conjecture_2_R2_H4_R1.main all_bounds W844LocalExclusions.result

end W844AbsoluteBounds

#print axioms W844AbsoluteBounds.eight_counts
#print axioms W844AbsoluteBounds.all_bounds
#print axioms W844AbsoluteBounds.all_exclusions
