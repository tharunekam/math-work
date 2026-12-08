import FourSetWitness
import FourProofP018

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter2477 : ¬NoShared 2477 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p6135523 (by decide +kernel))
    (positive 7 3 p6135523 (by decide +kernel))

theorem span2477 {m : ℕ} (lo : 2477 ≤ m) (hi : m < 2503) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2477
  · simpa only [same] using counter2477
  · exact False.elim (no_prime_in_gap (start:=2478) (ds:=[2,37,2,3,2,13,2,5,2,3,2,19,2,47,2,3,2,5,2,11,2,3,2,41,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2503 : ¬NoShared 2503 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p6265001 (by decide +kernel))
    (positive 3 4 p6265001 (by decide +kernel))

theorem span2503 {m : ℕ} (lo : 2503 ≤ m) (hi : m < 2521) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2503
  · simpa only [same] using counter2503
  · exact False.elim (no_prime_in_gap (start:=2504) (ds:=[2,3,2,23,2,13,2,3,2,7,2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2521 : ¬NoShared 2521 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 8 p6355001 (by decide +kernel))
    (positive 3 8 p6355001 (by decide +kernel))

theorem span2521 {m : ℕ} (lo : 2521 ≤ m) (hi : m < 2531) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2521
  · simpa only [same] using counter2521
  · exact False.elim (no_prime_in_gap (start:=2522) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2531 : ¬NoShared 2531 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p6405929 (by decide +kernel))
    (positive 9 4 p6405929 (by decide +kernel))

theorem span2531 {m : ℕ} (lo : 2531 ≤ m) (hi : m < 2539) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2531
  · simpa only [same] using counter2531
  · exact False.elim (no_prime_in_gap (start:=2532) (ds:=[2,17,2,3,2,43,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2539 : ¬NoShared 2539 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p6446513 (by decide +kernel))
    (positive 3 4 p6446513 (by decide +kernel))

theorem span2539 {m : ℕ} (lo : 2539 ≤ m) (hi : m < 2543) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2539
  · simpa only [same] using counter2539
  · exact False.elim (no_prime_in_gap (start:=2540) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2543 : ¬NoShared 2543 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p6466847 (by decide +kernel))
    (positive 2 3 p6466847 (by decide +kernel))

theorem span2543 {m : ℕ} (lo : 2543 ≤ m) (hi : m < 2549) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2543
  · simpa only [same] using counter2543
  · exact False.elim (no_prime_in_gap (start:=2544) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2549 : ¬NoShared 2549 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p6497399 (by decide +kernel))
    (positive 2 3 p6497399 (by decide +kernel))

theorem span2549 {m : ℕ} (lo : 2549 ≤ m) (hi : m < 2551) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2549
  · simpa only [same] using counter2549
  · exact False.elim (no_prime_in_gap (start:=2550) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2551 : ¬NoShared 2551 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p6507587 (by decide +kernel))
    (positive 8 3 p6507587 (by decide +kernel))

theorem span2551 {m : ℕ} (lo : 2551 ≤ m) (hi : m < 2557) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2551
  · simpa only [same] using counter2551
  · exact False.elim (no_prime_in_gap (start:=2552) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2557 : ¬NoShared 2557 :=
  overlap (k:=2) (l:=3) (by decide +kernel)
    (positive 5 12 p6517519 (by decide +kernel))
    (positive 8 12 p6517519 (by decide +kernel))

theorem span2557 {m : ℕ} (lo : 2557 ≤ m) (hi : m < 2579) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2557
  · simpa only [same] using counter2557
  · exact False.elim (no_prime_in_gap (start:=2558) (ds:=[2,3,2,13,2,11,2,3,2,17,2,7,2,3,2,31,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2579 : ¬NoShared 2579 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p6651217 (by decide +kernel))
    (positive 3 5 p6651217 (by decide +kernel))

theorem span2579 {m : ℕ} (lo : 2579 ≤ m) (hi : m < 2591) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2579
  · simpa only [same] using counter2579
  · exact False.elim (no_prime_in_gap (start:=2580) (ds:=[2,29,2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2591 : ¬NoShared 2591 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p6713279 (by decide +kernel))
    (positive 2 3 p6713279 (by decide +kernel))

theorem span2591 {m : ℕ} (lo : 2591 ≤ m) (hi : m < 2593) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2591
  · simpa only [same] using counter2591
  · exact False.elim (no_prime_in_gap (start:=2592) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2593 : ¬NoShared 2593 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p6723643 (by decide +kernel))
    (positive 7 3 p6723643 (by decide +kernel))

theorem span2593 {m : ℕ} (lo : 2593 ≤ m) (hi : m < 2609) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2593
  · simpa only [same] using counter2593
  · exact False.elim (no_prime_in_gap (start:=2594) (ds:=[2,3,2,7,2,23,2,3,2,19,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
