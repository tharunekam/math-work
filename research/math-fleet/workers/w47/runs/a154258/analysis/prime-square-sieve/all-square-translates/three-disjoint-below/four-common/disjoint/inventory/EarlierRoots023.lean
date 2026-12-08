import FourSetWitness
import FourProofP016

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter1847 : ¬NoShared 1847 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p3411377 (by decide +kernel))
    (positive 9 4 p3411377 (by decide +kernel))

theorem span1847 {m : ℕ} (lo : 1847 ≤ m) (hi : m < 1861) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1847
  · simpa only [same] using counter1847
  · exact False.elim (no_prime_in_gap (start:=1848) (ds:=[2,43,2,3,2,17,2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1861 : ¬NoShared 1861 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p3463319 (by decide +kernel))
    (positive 2 3 p3463319 (by decide +kernel))

theorem span1861 {m : ℕ} (lo : 1861 ≤ m) (hi : m < 1867) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1861
  · simpa only [same] using counter1861
  · exact False.elim (no_prime_in_gap (start:=1862) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1867 : ¬NoShared 1867 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p3485687 (by decide +kernel))
    (positive 2 3 p3485687 (by decide +kernel))

theorem span1867 {m : ℕ} (lo : 1867 ≤ m) (hi : m < 1871) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1867
  · simpa only [same] using counter1867
  · exact False.elim (no_prime_in_gap (start:=1868) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1871 : ¬NoShared 1871 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 7 p3500473 (by decide +kernel))
    (positive 3 7 p3500473 (by decide +kernel))

theorem span1871 {m : ℕ} (lo : 1871 ≤ m) (hi : m < 1873) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1871
  · simpa only [same] using counter1871
  · exact False.elim (no_prime_in_gap (start:=1872) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1873 : ¬NoShared 1873 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p3508073 (by decide +kernel))
    (positive 4 6 p3508073 (by decide +kernel))

theorem span1873 {m : ℕ} (lo : 1873 ≤ m) (hi : m < 1877) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1873
  · simpa only [same] using counter1873
  · exact False.elim (no_prime_in_gap (start:=1874) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1877 : ¬NoShared 1877 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 15 2 p3522521 (by decide +kernel))
    (positive 15 4 p3522521 (by decide +kernel))

theorem span1877 {m : ℕ} (lo : 1877 ≤ m) (hi : m < 1879) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1877
  · simpa only [same] using counter1877
  · exact False.elim (no_prime_in_gap (start:=1878) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1879 : ¬NoShared 1879 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p3530609 (by decide +kernel))
    (positive 9 4 p3530609 (by decide +kernel))

theorem span1879 {m : ℕ} (lo : 1879 ≤ m) (hi : m < 1889) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1879
  · simpa only [same] using counter1879
  · exact False.elim (no_prime_in_gap (start:=1880) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1889 : ¬NoShared 1889 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p3568307 (by decide +kernel))
    (positive 8 3 p3568307 (by decide +kernel))

theorem span1889 {m : ℕ} (lo : 1889 ≤ m) (hi : m < 1901) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1889
  · simpa only [same] using counter1889
  · exact False.elim (no_prime_in_gap (start:=1890) (ds:=[2,31,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1901 : ¬NoShared 1901 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p3613787 (by decide +kernel))
    (positive 8 3 p3613787 (by decide +kernel))

theorem span1901 {m : ℕ} (lo : 1901 ≤ m) (hi : m < 1907) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1901
  · simpa only [same] using counter1901
  · exact False.elim (no_prime_in_gap (start:=1902) (ds:=[2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1907 : ¬NoShared 1907 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p3636617 (by decide +kernel))
    (positive 9 4 p3636617 (by decide +kernel))

theorem span1907 {m : ℕ} (lo : 1907 ≤ m) (hi : m < 1913) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1907
  · simpa only [same] using counter1907
  · exact False.elim (no_prime_in_gap (start:=1908) (ds:=[2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1913 : ¬NoShared 1913 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p3659567 (by decide +kernel))
    (positive 2 3 p3659567 (by decide +kernel))

theorem span1913 {m : ℕ} (lo : 1913 ≤ m) (hi : m < 1931) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1913
  · simpa only [same] using counter1913
  · exact False.elim (no_prime_in_gap (start:=1914) (ds:=[2,5,2,3,2,19,2,17,2,3,2,5,2,41,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1931 : ¬NoShared 1931 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p3728759 (by decide +kernel))
    (positive 2 3 p3728759 (by decide +kernel))

theorem span1931 {m : ℕ} (lo : 1931 ≤ m) (hi : m < 1933) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1931
  · simpa only [same] using counter1931
  · exact False.elim (no_prime_in_gap (start:=1932) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
