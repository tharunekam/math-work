import FourSetWitness
import FourProofP015
import FourProofP016

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter1567 : ¬NoShared 1567 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p2455487 (by decide +kernel))
    (positive 2 3 p2455487 (by decide +kernel))

theorem span1567 {m : ℕ} (lo : 1567 ≤ m) (hi : m < 1571) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1567
  · simpa only [same] using counter1567
  · exact False.elim (no_prime_in_gap (start:=1568) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1571 : ¬NoShared 1571 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p2468027 (by decide +kernel))
    (positive 8 3 p2468027 (by decide +kernel))

theorem span1571 {m : ℕ} (lo : 1571 ≤ m) (hi : m < 1579) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1571
  · simpa only [same] using counter1571
  · exact False.elim (no_prime_in_gap (start:=1572) (ds:=[2,11,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1579 : ¬NoShared 1579 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p2493233 (by decide +kernel))
    (positive 3 4 p2493233 (by decide +kernel))

theorem span1579 {m : ℕ} (lo : 1579 ≤ m) (hi : m < 1583) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1579
  · simpa only [same] using counter1579
  · exact False.elim (no_prime_in_gap (start:=1580) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1583 : ¬NoShared 1583 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p2505857 (by decide +kernel))
    (positive 9 4 p2505857 (by decide +kernel))

theorem span1583 {m : ℕ} (lo : 1583 ≤ m) (hi : m < 1597) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1583
  · simpa only [same] using counter1583
  · exact False.elim (no_prime_in_gap (start:=1584) (ds:=[2,5,2,3,2,7,2,37,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1597 : ¬NoShared 1597 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p2550407 (by decide +kernel))
    (positive 2 3 p2550407 (by decide +kernel))

theorem span1597 {m : ℕ} (lo : 1597 ≤ m) (hi : m < 1601) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1597
  · simpa only [same] using counter1597
  · exact False.elim (no_prime_in_gap (start:=1598) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1601 : ¬NoShared 1601 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p2563199 (by decide +kernel))
    (positive 2 3 p2563199 (by decide +kernel))

theorem span1601 {m : ℕ} (lo : 1601 ≤ m) (hi : m < 1607) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1601
  · simpa only [same] using counter1601
  · exact False.elim (no_prime_in_gap (start:=1602) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1607 : ¬NoShared 1607 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p2582443 (by decide +kernel))
    (positive 7 3 p2582443 (by decide +kernel))

theorem span1607 {m : ℕ} (lo : 1607 ≤ m) (hi : m < 1609) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1607
  · simpa only [same] using counter1607
  · exact False.elim (no_prime_in_gap (start:=1608) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1609 : ¬NoShared 1609 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p2588827 (by decide +kernel))
    (positive 2 6 p2588827 (by decide +kernel))

theorem span1609 {m : ℕ} (lo : 1609 ≤ m) (hi : m < 1613) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1609
  · simpa only [same] using counter1609
  · exact False.elim (no_prime_in_gap (start:=1610) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1613 : ¬NoShared 1613 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p2601763 (by decide +kernel))
    (positive 7 3 p2601763 (by decide +kernel))

theorem span1613 {m : ℕ} (lo : 1613 ≤ m) (hi : m < 1619) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1613
  · simpa only [same] using counter1613
  · exact False.elim (no_prime_in_gap (start:=1614) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1619 : ¬NoShared 1619 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p2621159 (by decide +kernel))
    (positive 2 3 p2621159 (by decide +kernel))

theorem span1619 {m : ℕ} (lo : 1619 ≤ m) (hi : m < 1621) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1619
  · simpa only [same] using counter1619
  · exact False.elim (no_prime_in_gap (start:=1620) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1621 : ¬NoShared 1621 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p2627627 (by decide +kernel))
    (positive 8 3 p2627627 (by decide +kernel))

theorem span1621 {m : ℕ} (lo : 1621 ≤ m) (hi : m < 1627) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1621
  · simpa only [same] using counter1621
  · exact False.elim (no_prime_in_gap (start:=1622) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1627 : ¬NoShared 1627 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p2647097 (by decide +kernel))
    (positive 9 4 p2647097 (by decide +kernel))

theorem span1627 {m : ℕ} (lo : 1627 ≤ m) (hi : m < 1637) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1627
  · simpa only [same] using counter1627
  · exact False.elim (no_prime_in_gap (start:=1628) (ds:=[2,3,2,7,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
