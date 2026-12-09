import SortedWindow

namespace WilsonSortedWindow
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Every 31-prime support of an index through this bound has all its
primes at most 507. The computation checks each possible positive
multiple of its product, including nonsquarefree candidates. -/
theorem floor_31_4 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 4007231932061350595712661) :
    (m*(m+1)).primeFactors.card < 31 := by
  let primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503]
  exact no_count_sorted (t:=113) (u:=507) (M:=4007231932061350595712661) primes
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pos small

#print axioms floor_31_4
end WilsonSortedWindow
