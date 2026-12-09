import SortedWindow

namespace WilsonSortedWindow
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Every 28-prime support of an index through this bound has all its
primes at most 213. The computation checks each possible positive
multiple of its product, including nonsquarefree candidates. -/
theorem floor_28_2 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 2265557819873507185294) :
    (m*(m+1)).primeFactors.card < 28 := by
  let primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211]
  exact no_count_sorted (t:=103) (u:=213) (M:=2265557819873507185294) primes
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pos small

#print axioms floor_28_2
end WilsonSortedWindow
