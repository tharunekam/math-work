import FourSetWitness
import FourProofP016

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter1637 : ¬NoShared 1637 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p2679763 (by decide +kernel))
    (positive 7 3 p2679763 (by decide +kernel))

theorem span1637 {m : ℕ} (lo : 1637 ≤ m) (hi : m < 1657) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1637
  · simpa only [same] using counter1637
  · exact False.elim (no_prime_in_gap (start:=1638) (ds:=[2,11,2,3,2,31,2,5,2,3,2,17,2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1657 : ¬NoShared 1657 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p2745643 (by decide +kernel))
    (positive 7 3 p2745643 (by decide +kernel))

theorem span1657 {m : ℕ} (lo : 1657 ≤ m) (hi : m < 1663) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1657
  · simpa only [same] using counter1657
  · exact False.elim (no_prime_in_gap (start:=1658) (ds:=[2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1663 : ¬NoShared 1663 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p2765513 (by decide +kernel))
    (positive 4 6 p2765513 (by decide +kernel))

theorem span1663 {m : ℕ} (lo : 1663 ≤ m) (hi : m < 1667) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1663
  · simpa only [same] using counter1663
  · exact False.elim (no_prime_in_gap (start:=1664) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1667 : ¬NoShared 1667 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p2778833 (by decide +kernel))
    (positive 4 6 p2778833 (by decide +kernel))

theorem span1667 {m : ℕ} (lo : 1667 ≤ m) (hi : m < 1669) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1667
  · simpa only [same] using counter1667
  · exact False.elim (no_prime_in_gap (start:=1668) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1669 : ¬NoShared 1669 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 6 p2785487 (by decide +kernel))
    (positive 8 6 p2785487 (by decide +kernel))

theorem span1669 {m : ℕ} (lo : 1669 ≤ m) (hi : m < 1693) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1669
  · simpa only [same] using counter1669
  · exact False.elim (no_prime_in_gap (start:=1670) (ds:=[2,3,2,7,2,5,2,3,2,23,2,41,2,3,2,5,2,7,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1693 : ¬NoShared 1693 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p2866247 (by decide +kernel))
    (positive 2 3 p2866247 (by decide +kernel))

theorem span1693 {m : ℕ} (lo : 1693 ≤ m) (hi : m < 1697) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1693
  · simpa only [same] using counter1693
  · exact False.elim (no_prime_in_gap (start:=1694) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1697 : ¬NoShared 1697 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p2879803 (by decide +kernel))
    (positive 7 3 p2879803 (by decide +kernel))

theorem span1697 {m : ℕ} (lo : 1697 ≤ m) (hi : m < 1699) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1697
  · simpa only [same] using counter1697
  · exact False.elim (no_prime_in_gap (start:=1698) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1699 : ¬NoShared 1699 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p2886593 (by decide +kernel))
    (positive 3 4 p2886593 (by decide +kernel))

theorem span1699 {m : ℕ} (lo : 1699 ≤ m) (hi : m < 1709) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1699
  · simpa only [same] using counter1699
  · exact False.elim (no_prime_in_gap (start:=1700) (ds:=[2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1709 : ¬NoShared 1709 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p2920649 (by decide +kernel))
    (positive 9 4 p2920649 (by decide +kernel))

theorem span1709 {m : ℕ} (lo : 1709 ≤ m) (hi : m < 1721) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1709
  · simpa only [same] using counter1709
  · exact False.elim (no_prime_in_gap (start:=1710) (ds:=[2,29,2,3,2,5,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1721 : ¬NoShared 1721 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p2961839 (by decide +kernel))
    (positive 2 3 p2961839 (by decide +kernel))

theorem span1721 {m : ℕ} (lo : 1721 ≤ m) (hi : m < 1723) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1721
  · simpa only [same] using counter1721
  · exact False.elim (no_prime_in_gap (start:=1722) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1723 : ¬NoShared 1723 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p2968697 (by decide +kernel))
    (positive 9 4 p2968697 (by decide +kernel))

theorem span1723 {m : ℕ} (lo : 1723 ≤ m) (hi : m < 1733) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1723
  · simpa only [same] using counter1723
  · exact False.elim (no_prime_in_gap (start:=1724) (ds:=[2,3,2,11,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1733 : ¬NoShared 1733 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p3003281 (by decide +kernel))
    (positive 3 4 p3003281 (by decide +kernel))

theorem span1733 {m : ℕ} (lo : 1733 ≤ m) (hi : m < 1741) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1733
  · simpa only [same] using counter1733
  · exact False.elim (no_prime_in_gap (start:=1734) (ds:=[2,5,2,3,2,37,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
