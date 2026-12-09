import SortedWindow

namespace WilsonSortedWindow
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Every 32-prime support of an index through this bound has all its
primes at most 261. The computation checks each possible positive
multiple of its product, including nonsquarefree candidates. -/
theorem floor_32_2 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 32431357635863095047500909) :
    (m*(m+1)).primeFactors.card < 32 := by
  let primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257]
  exact no_count_sorted (t:=127) (u:=261) (M:=32431357635863095047500909) primes
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pos small

#print axioms floor_32_2
end WilsonSortedWindow
