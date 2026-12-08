import FourSetWitness
import FourProofP016
import FourProofP017

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter1933 : ¬NoShared 1933 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 5 6 p3736423 (by decide +kernel))
    (positive 7 6 p3736423 (by decide +kernel))

theorem span1933 {m : ℕ} (lo : 1933 ≤ m) (hi : m < 1949) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1933
  · simpa only [same] using counter1933
  · exact False.elim (no_prime_in_gap (start:=1934) (ds:=[2,3,2,13,2,7,2,3,2,29,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1949 : ¬NoShared 1949 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p3798593 (by decide +kernel))
    (positive 3 4 p3798593 (by decide +kernel))

theorem span1949 {m : ℕ} (lo : 1949 ≤ m) (hi : m < 1951) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1949
  · simpa only [same] using counter1949
  · exact False.elim (no_prime_in_gap (start:=1950) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1951 : ¬NoShared 1951 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p3806347 (by decide +kernel))
    (positive 2 6 p3806347 (by decide +kernel))

theorem span1951 {m : ℕ} (lo : 1951 ≤ m) (hi : m < 1973) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1951
  · simpa only [same] using counter1951
  · exact False.elim (no_prime_in_gap (start:=1952) (ds:=[2,3,2,5,2,19,2,3,2,37,2,13,2,3,2,7,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1973 : ¬NoShared 1973 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p3892697 (by decide +kernel))
    (positive 9 4 p3892697 (by decide +kernel))

theorem span1973 {m : ℕ} (lo : 1973 ≤ m) (hi : m < 1979) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1973
  · simpa only [same] using counter1973
  · exact False.elim (no_prime_in_gap (start:=1974) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1979 : ¬NoShared 1979 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p3916439 (by decide +kernel))
    (positive 2 3 p3916439 (by decide +kernel))

theorem span1979 {m : ℕ} (lo : 1979 ≤ m) (hi : m < 1987) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1979
  · simpa only [same] using counter1979
  · exact False.elim (no_prime_in_gap (start:=1980) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1987 : ¬NoShared 1987 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p3948163 (by decide +kernel))
    (positive 7 3 p3948163 (by decide +kernel))

theorem span1987 {m : ℕ} (lo : 1987 ≤ m) (hi : m < 1993) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1987
  · simpa only [same] using counter1987
  · exact False.elim (no_prime_in_gap (start:=1988) (ds:=[2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1993 : ¬NoShared 1993 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p3971993 (by decide +kernel))
    (positive 4 6 p3971993 (by decide +kernel))

theorem span1993 {m : ℕ} (lo : 1993 ≤ m) (hi : m < 1997) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1993
  · simpa only [same] using counter1993
  · exact False.elim (no_prime_in_gap (start:=1994) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1997 : ¬NoShared 1997 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p3988007 (by decide +kernel))
    (positive 2 3 p3988007 (by decide +kernel))

theorem span1997 {m : ℕ} (lo : 1997 ≤ m) (hi : m < 1999) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1997
  · simpa only [same] using counter1997
  · exact False.elim (no_prime_in_gap (start:=1998) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1999 : ¬NoShared 1999 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p3995977 (by decide +kernel))
    (positive 3 5 p3995977 (by decide +kernel))

theorem span1999 {m : ℕ} (lo : 1999 ≤ m) (hi : m < 2003) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1999
  · simpa only [same] using counter1999
  · exact False.elim (no_prime_in_gap (start:=2000) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2003 : ¬NoShared 2003 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p4011977 (by decide +kernel))
    (positive 9 4 p4011977 (by decide +kernel))

theorem span2003 {m : ℕ} (lo : 2003 ≤ m) (hi : m < 2011) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2003
  · simpa only [same] using counter2003
  · exact False.elim (no_prime_in_gap (start:=2004) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2011 : ¬NoShared 2011 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 8 p4043681 (by decide +kernel))
    (positive 3 8 p4043681 (by decide +kernel))

theorem span2011 {m : ℕ} (lo : 2011 ≤ m) (hi : m < 2017) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2011
  · simpa only [same] using counter2011
  · exact False.elim (no_prime_in_gap (start:=2012) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2017 : ¬NoShared 2017 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p4068283 (by decide +kernel))
    (positive 7 3 p4068283 (by decide +kernel))

theorem span2017 {m : ℕ} (lo : 2017 ≤ m) (hi : m < 2027) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2017
  · simpa only [same] using counter2017
  · exact False.elim (no_prime_in_gap (start:=2018) (ds:=[2,3,2,43,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
