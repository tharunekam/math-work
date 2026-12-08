import FourSetWitness
import FourProofP016

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter1741 : ¬NoShared 1741 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p3031079 (by decide +kernel))
    (positive 2 3 p3031079 (by decide +kernel))

theorem span1741 {m : ℕ} (lo : 1741 ≤ m) (hi : m < 1747) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1741
  · simpa only [same] using counter1741
  · exact False.elim (no_prime_in_gap (start:=1742) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1747 : ¬NoShared 1747 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p3052003 (by decide +kernel))
    (positive 7 3 p3052003 (by decide +kernel))

theorem span1747 {m : ℕ} (lo : 1747 ≤ m) (hi : m < 1753) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1747
  · simpa only [same] using counter1747
  · exact False.elim (no_prime_in_gap (start:=1748) (ds:=[2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1753 : ¬NoShared 1753 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p3072977 (by decide +kernel))
    (positive 9 4 p3072977 (by decide +kernel))

theorem span1753 {m : ℕ} (lo : 1753 ≤ m) (hi : m < 1759) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1753
  · simpa only [same] using counter1753
  · exact False.elim (no_prime_in_gap (start:=1754) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1759 : ¬NoShared 1759 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p3094073 (by decide +kernel))
    (positive 3 4 p3094073 (by decide +kernel))

theorem span1759 {m : ℕ} (lo : 1759 ≤ m) (hi : m < 1777) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1759
  · simpa only [same] using counter1759
  · exact False.elim (no_prime_in_gap (start:=1760) (ds:=[2,3,2,41,2,5,2,3,2,29,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1777 : ¬NoShared 1777 :=
  overlap (k:=1) (l:=3) (by decide +kernel)
    (positive 12 4 p3157579 (by decide +kernel))
    (positive 6 7 p3157579 (by decide +kernel))

theorem span1777 {m : ℕ} (lo : 1777 ≤ m) (hi : m < 1783) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1777
  · simpa only [same] using counter1777
  · exact False.elim (no_prime_in_gap (start:=1778) (ds:=[2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1783 : ¬NoShared 1783 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p3179087 (by decide +kernel))
    (positive 2 3 p3179087 (by decide +kernel))

theorem span1783 {m : ℕ} (lo : 1783 ≤ m) (hi : m < 1787) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1783
  · simpa only [same] using counter1783
  · exact False.elim (no_prime_in_gap (start:=1784) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1787 : ¬NoShared 1787 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p3193363 (by decide +kernel))
    (positive 7 3 p3193363 (by decide +kernel))

theorem span1787 {m : ℕ} (lo : 1787 ≤ m) (hi : m < 1789) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1787
  · simpa only [same] using counter1787
  · exact False.elim (no_prime_in_gap (start:=1788) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1789 : ¬NoShared 1789 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p3200507 (by decide +kernel))
    (positive 8 3 p3200507 (by decide +kernel))

theorem span1789 {m : ℕ} (lo : 1789 ≤ m) (hi : m < 1801) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1789
  · simpa only [same] using counter1789
  · exact False.elim (no_prime_in_gap (start:=1790) (ds:=[2,3,2,11,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1801 : ¬NoShared 1801 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p3243587 (by decide +kernel))
    (positive 8 3 p3243587 (by decide +kernel))

theorem span1801 {m : ℕ} (lo : 1801 ≤ m) (hi : m < 1811) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1801
  · simpa only [same] using counter1801
  · exact False.elim (no_prime_in_gap (start:=1802) (ds:=[2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1811 : ¬NoShared 1811 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 8 p3279281 (by decide +kernel))
    (positive 3 8 p3279281 (by decide +kernel))

theorem span1811 {m : ℕ} (lo : 1811 ≤ m) (hi : m < 1823) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1811
  · simpa only [same] using counter1811
  · exact False.elim (no_prime_in_gap (start:=1812) (ds:=[2,7,2,3,2,23,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1823 : ¬NoShared 1823 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 8 p3322889 (by decide +kernel))
    (positive 3 8 p3322889 (by decide +kernel))

theorem span1823 {m : ℕ} (lo : 1823 ≤ m) (hi : m < 1831) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1823
  · simpa only [same] using counter1823
  · exact False.elim (no_prime_in_gap (start:=1824) (ds:=[2,5,2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1831 : ¬NoShared 1831 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p3352537 (by decide +kernel))
    (positive 3 5 p3352537 (by decide +kernel))

theorem span1831 {m : ℕ} (lo : 1831 ≤ m) (hi : m < 1847) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1831
  · simpa only [same] using counter1831
  · exact False.elim (no_prime_in_gap (start:=1832) (ds:=[2,3,2,5,2,11,2,3,2,7,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
