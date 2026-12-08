import FourSetWitness
import FourProofP015

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter1483 : ¬NoShared 1483 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 7 p2199121 (by decide +kernel))
    (positive 3 7 p2199121 (by decide +kernel))

theorem span1483 {m : ℕ} (lo : 1483 ≤ m) (hi : m < 1487) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1483
  · simpa only [same] using counter1483
  · exact False.elim (no_prime_in_gap (start:=1484) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1487 : ¬NoShared 1487 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p2211161 (by decide +kernel))
    (positive 3 4 p2211161 (by decide +kernel))

theorem span1487 {m : ℕ} (lo : 1487 ≤ m) (hi : m < 1489) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1487
  · simpa only [same] using counter1487
  · exact False.elim (no_prime_in_gap (start:=1488) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1489 : ¬NoShared 1489 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p2217113 (by decide +kernel))
    (positive 3 4 p2217113 (by decide +kernel))

theorem span1489 {m : ℕ} (lo : 1489 ≤ m) (hi : m < 1493) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1489
  · simpa only [same] using counter1489
  · exact False.elim (no_prime_in_gap (start:=1490) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1493 : ¬NoShared 1493 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p2229043 (by decide +kernel))
    (positive 7 3 p2229043 (by decide +kernel))

theorem span1493 {m : ℕ} (lo : 1493 ≤ m) (hi : m < 1499) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1493
  · simpa only [same] using counter1493
  · exact False.elim (no_prime_in_gap (start:=1494) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1499 : ¬NoShared 1499 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p2246999 (by decide +kernel))
    (positive 2 3 p2246999 (by decide +kernel))

theorem span1499 {m : ℕ} (lo : 1499 ≤ m) (hi : m < 1511) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1499
  · simpa only [same] using counter1499
  · exact False.elim (no_prime_in_gap (start:=1500) (ds:=[2,19,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1511 : ¬NoShared 1511 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p2283067 (by decide +kernel))
    (positive 2 6 p2283067 (by decide +kernel))

theorem span1511 {m : ℕ} (lo : 1511 ≤ m) (hi : m < 1523) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1511
  · simpa only [same] using counter1511
  · exact False.elim (no_prime_in_gap (start:=1512) (ds:=[2,17,2,3,2,37,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1523 : ¬NoShared 1523 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p2319521 (by decide +kernel))
    (positive 3 4 p2319521 (by decide +kernel))

theorem span1523 {m : ℕ} (lo : 1523 ≤ m) (hi : m < 1531) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1523
  · simpa only [same] using counter1523
  · exact False.elim (no_prime_in_gap (start:=1524) (ds:=[2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1531 : ¬NoShared 1531 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p2343899 (by decide +kernel))
    (positive 2 6 p2343899 (by decide +kernel))

theorem span1531 {m : ℕ} (lo : 1531 ≤ m) (hi : m < 1543) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1531
  · simpa only [same] using counter1531
  · exact False.elim (no_prime_in_gap (start:=1532) (ds:=[2,3,2,5,2,29,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1543 : ¬NoShared 1543 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p2380841 (by decide +kernel))
    (positive 3 4 p2380841 (by decide +kernel))

theorem span1543 {m : ℕ} (lo : 1543 ≤ m) (hi : m < 1549) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1543
  · simpa only [same] using counter1543
  · exact False.elim (no_prime_in_gap (start:=1544) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1549 : ¬NoShared 1549 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p2399399 (by decide +kernel))
    (positive 2 3 p2399399 (by decide +kernel))

theorem span1549 {m : ℕ} (lo : 1549 ≤ m) (hi : m < 1553) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1549
  · simpa only [same] using counter1549
  · exact False.elim (no_prime_in_gap (start:=1550) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1553 : ¬NoShared 1553 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p2411777 (by decide +kernel))
    (positive 9 4 p2411777 (by decide +kernel))

theorem span1553 {m : ℕ} (lo : 1553 ≤ m) (hi : m < 1559) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1553
  · simpa only [same] using counter1553
  · exact False.elim (no_prime_in_gap (start:=1554) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1559 : ¬NoShared 1559 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p2430457 (by decide +kernel))
    (positive 3 5 p2430457 (by decide +kernel))

theorem span1559 {m : ℕ} (lo : 1559 ≤ m) (hi : m < 1567) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1559
  · simpa only [same] using counter1559
  · exact False.elim (no_prime_in_gap (start:=1560) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
