import Support53791Data
import Support53791Prune

namespace Erdos1052.Support53791.Instance

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The whole annotated support tree passes the generic transition, bound and output checks. -/
theorem tree_checked : tree.check need ban down (gatesFor primes) low patterns = true := by
  decide +kernel

theorem tree_lo : tree.lo = initial := by decide +kernel

theorem tree_hi : tree.hi = ((2^primes.length-1) ^^^ blocked) := by decide +kernel

/-- The numerical meaning of the mask used when the search stops splitting. -/
theorem low_primes : smallPrimes primes low = primes.filter (· ≤ 1000000000) := by
  decide +kernel

/-- All nine low-prime lists, with the common and baseline entries included. -/
def physicalPatterns : List (List Nat) := [
  [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791, 107581, 131071, 166783, 215161, 262111, 524221, 524287, 1048573, 4194271, 10747903, 13770751, 88757287],
  [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791, 107581, 131071, 166783, 215161, 262111, 524221, 524287, 1048573, 4194271, 10747903, 13770751, 88757287, 564582463],
  [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791, 107581, 131071, 166783, 215161, 262111, 524221, 524287, 1048573, 4194271, 10747903, 13770751, 90424351],
  [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791, 107581, 131071, 166783, 215161, 262111, 524221, 524287, 1048573, 4194271, 10747903, 13770751, 90424351, 440532991],
  [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791, 107581, 131071, 166783, 215161, 262111, 524221, 524287, 1048573, 4194271, 10747903, 13770751, 90424351, 564582463],
  [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791, 107581, 131071, 166783, 215161, 262111, 524221, 524287, 1048573, 4194271, 10747903, 13770751, 138589183, 440532991, 564582463],
  [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791, 107581, 131071, 166783, 215161, 262111, 524221, 524287, 1048573, 4194271, 10747903, 27540607, 33554167, 90424351, 138589183],
  [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791, 107581, 131071, 166783, 215161, 262111, 524221, 524287, 1048573, 4194271, 10747903, 27540607, 33554167, 90424351, 141108223],
  [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791, 107581, 131071, 166783, 215161, 262111, 524287, 541363, 1048573, 4194271, 10747903, 13770751, 27540607, 33554167, 141108223]
]

theorem decoded_patterns : patterns.map (smallPrimes primes) = physicalPatterns := by
  decide +kernel

/-- Values common to every accepted mask. -/
def commonMask : Nat := patterns.foldl (fun x y => x &&& y) (2^primes.length-1)

theorem decoded_common : smallPrimes primes commonMask =
  [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791, 107581, 131071, 166783, 215161, 262111, 524287, 1048573, 4194271, 10747903] := by
  decide +kernel

theorem additional_forced : (smallPrimes primes commonMask).filter
    (fun p => !([3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791] : List Nat).contains p) =
  [107581, 131071, 166783, 215161, 262111, 524287, 1048573, 4194271, 10747903] := by
  decide +kernel

/-- Every physical output row contains all nine additional forced divisors. -/
def forcedValues : List Nat := [107581, 131071, 166783, 215161, 262111, 524287, 1048573, 4194271, 10747903]

private theorem forcedCheck : patterns.all (fun m =>
    forcedValues.all (fun p => (smallPrimes primes m).contains p)) = true := by
  decide +kernel

theorem forced_in_row {m p : Nat} (hm : m ∈ patterns) (hp : p ∈ forcedValues) :
    p ∈ smallPrimes primes m := by
  have row := List.all_eq_true.mp forcedCheck m hm
  exact List.contains_iff_mem.mp (List.all_eq_true.mp row p hp)

end Erdos1052.Support53791.Instance
