import FourSetWitness
import FourProofP015

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter1409 : ¬NoShared 1409 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1985279 (by decide +kernel))
    (positive 2 3 p1985279 (by decide +kernel))

theorem span1409 {m : ℕ} (lo : 1409 ≤ m) (hi : m < 1423) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1409
  · simpa only [same] using counter1409
  · exact False.elim (no_prime_in_gap (start:=1410) (ds:=[2,17,2,3,2,5,2,13,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1423 : ¬NoShared 1423 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p2024873 (by decide +kernel))
    (positive 4 6 p2024873 (by decide +kernel))

theorem span1423 {m : ℕ} (lo : 1423 ≤ m) (hi : m < 1427) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1423
  · simpa only [same] using counter1423
  · exact False.elim (no_prime_in_gap (start:=1424) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1427 : ¬NoShared 1427 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p2036323 (by decide +kernel))
    (positive 7 3 p2036323 (by decide +kernel))

theorem span1427 {m : ℕ} (lo : 1427 ≤ m) (hi : m < 1429) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1427
  · simpa only [same] using counter1427
  · exact False.elim (no_prime_in_gap (start:=1428) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1429 : ¬NoShared 1429 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p2042039 (by decide +kernel))
    (positive 2 3 p2042039 (by decide +kernel))

theorem span1429 {m : ℕ} (lo : 1429 ≤ m) (hi : m < 1433) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1429
  · simpa only [same] using counter1429
  · exact False.elim (no_prime_in_gap (start:=1430) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1433 : ¬NoShared 1433 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p2053427 (by decide +kernel))
    (positive 2 6 p2053427 (by decide +kernel))

theorem span1433 {m : ℕ} (lo : 1433 ≤ m) (hi : m < 1439) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1433
  · simpa only [same] using counter1433
  · exact False.elim (no_prime_in_gap (start:=1434) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1439 : ¬NoShared 1439 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 7 p2070553 (by decide +kernel))
    (positive 3 7 p2070553 (by decide +kernel))

theorem span1439 {m : ℕ} (lo : 1439 ≤ m) (hi : m < 1447) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1439
  · simpa only [same] using counter1439
  · exact False.elim (no_prime_in_gap (start:=1440) (ds:=[2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1447 : ¬NoShared 1447 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p2093807 (by decide +kernel))
    (positive 2 3 p2093807 (by decide +kernel))

theorem span1447 {m : ℕ} (lo : 1447 ≤ m) (hi : m < 1451) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1447
  · simpa only [same] using counter1447
  · exact False.elim (no_prime_in_gap (start:=1448) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1451 : ¬NoShared 1451 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p2105377 (by decide +kernel))
    (positive 3 5 p2105377 (by decide +kernel))

theorem span1451 {m : ℕ} (lo : 1451 ≤ m) (hi : m < 1453) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1451
  · simpa only [same] using counter1451
  · exact False.elim (no_prime_in_gap (start:=1452) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1453 : ¬NoShared 1453 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p2111177 (by decide +kernel))
    (positive 9 4 p2111177 (by decide +kernel))

theorem span1453 {m : ℕ} (lo : 1453 ≤ m) (hi : m < 1459) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1453
  · simpa only [same] using counter1453
  · exact False.elim (no_prime_in_gap (start:=1454) (ds:=[2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1459 : ¬NoShared 1459 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p2128667 (by decide +kernel))
    (positive 8 3 p2128667 (by decide +kernel))

theorem span1459 {m : ℕ} (lo : 1459 ≤ m) (hi : m < 1471) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1459
  · simpa only [same] using counter1459
  · exact False.elim (no_prime_in_gap (start:=1460) (ds:=[2,3,2,7,2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1471 : ¬NoShared 1471 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p2163827 (by decide +kernel))
    (positive 8 3 p2163827 (by decide +kernel))

theorem span1471 {m : ℕ} (lo : 1471 ≤ m) (hi : m < 1481) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1471
  · simpa only [same] using counter1471
  · exact False.elim (no_prime_in_gap (start:=1472) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1481 : ¬NoShared 1481 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p2193353 (by decide +kernel))
    (positive 3 4 p2193353 (by decide +kernel))

theorem span1481 {m : ℕ} (lo : 1481 ≤ m) (hi : m < 1483) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1481
  · simpa only [same] using counter1481
  · exact False.elim (no_prime_in_gap (start:=1482) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
