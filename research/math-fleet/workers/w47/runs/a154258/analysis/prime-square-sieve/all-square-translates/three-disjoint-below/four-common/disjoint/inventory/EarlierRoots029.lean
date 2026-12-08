import FourSetWitness
import FourProofP017
import FourProofP018

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter2389 : ¬NoShared 2389 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p5707319 (by decide +kernel))
    (positive 2 3 p5707319 (by decide +kernel))

theorem span2389 {m : ℕ} (lo : 2389 ≤ m) (hi : m < 2393) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2389
  · simpa only [same] using counter2389
  · exact False.elim (no_prime_in_gap (start:=2390) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2393 : ¬NoShared 2393 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p5726447 (by decide +kernel))
    (positive 2 3 p5726447 (by decide +kernel))

theorem span2393 {m : ℕ} (lo : 2393 ≤ m) (hi : m < 2399) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2393
  · simpa only [same] using counter2393
  · exact False.elim (no_prime_in_gap (start:=2394) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2399 : ¬NoShared 2399 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p5755187 (by decide +kernel))
    (positive 8 3 p5755187 (by decide +kernel))

theorem span2399 {m : ℕ} (lo : 2399 ≤ m) (hi : m < 2411) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2399
  · simpa only [same] using counter2399
  · exact False.elim (no_prime_in_gap (start:=2400) (ds:=[2,7,2,3,2,5,2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2411 : ¬NoShared 2411 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p5812907 (by decide +kernel))
    (positive 8 3 p5812907 (by decide +kernel))

theorem span2411 {m : ℕ} (lo : 2411 ≤ m) (hi : m < 2417) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2411
  · simpa only [same] using counter2411
  · exact False.elim (no_prime_in_gap (start:=2412) (ds:=[2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2417 : ¬NoShared 2417 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p5841883 (by decide +kernel))
    (positive 7 3 p5841883 (by decide +kernel))

theorem span2417 {m : ℕ} (lo : 2417 ≤ m) (hi : m < 2423) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2417
  · simpa only [same] using counter2417
  · exact False.elim (no_prime_in_gap (start:=2418) (ds:=[2,41,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2423 : ¬NoShared 2423 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p5870927 (by decide +kernel))
    (positive 2 3 p5870927 (by decide +kernel))

theorem span2423 {m : ℕ} (lo : 2423 ≤ m) (hi : m < 2437) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2423
  · simpa only [same] using counter2423
  · exact False.elim (no_prime_in_gap (start:=2424) (ds:=[2,5,2,3,2,7,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2437 : ¬NoShared 2437 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p5938913 (by decide +kernel))
    (positive 4 6 p5938913 (by decide +kernel))

theorem span2437 {m : ℕ} (lo : 2437 ≤ m) (hi : m < 2441) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2437
  · simpa only [same] using counter2437
  · exact False.elim (no_prime_in_gap (start:=2438) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2441 : ¬NoShared 2441 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p5958473 (by decide +kernel))
    (positive 3 4 p5958473 (by decide +kernel))

theorem span2441 {m : ℕ} (lo : 2441 ≤ m) (hi : m < 2447) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2441
  · simpa only [same] using counter2441
  · exact False.elim (no_prime_in_gap (start:=2442) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2447 : ¬NoShared 2447 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p5987803 (by decide +kernel))
    (positive 7 3 p5987803 (by decide +kernel))

theorem span2447 {m : ℕ} (lo : 2447 ≤ m) (hi : m < 2459) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2447
  · simpa only [same] using counter2447
  · exact False.elim (no_prime_in_gap (start:=2448) (ds:=[2,31,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2459 : ¬NoShared 2459 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p6046657 (by decide +kernel))
    (positive 3 5 p6046657 (by decide +kernel))

theorem span2459 {m : ℕ} (lo : 2459 ≤ m) (hi : m < 2467) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2459
  · simpa only [same] using counter2459
  · exact False.elim (no_prime_in_gap (start:=2460) (ds:=[2,23,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2467 : ¬NoShared 2467 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p6086057 (by decide +kernel))
    (positive 9 4 p6086057 (by decide +kernel))

theorem span2467 {m : ℕ} (lo : 2467 ≤ m) (hi : m < 2473) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2467
  · simpa only [same] using counter2467
  · exact False.elim (no_prime_in_gap (start:=2468) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2473 : ¬NoShared 2473 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p6115667 (by decide +kernel))
    (positive 2 6 p6115667 (by decide +kernel))

theorem span2473 {m : ℕ} (lo : 2473 ≤ m) (hi : m < 2477) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2473
  · simpa only [same] using counter2473
  · exact False.elim (no_prime_in_gap (start:=2474) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
