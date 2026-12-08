import FourSetWitness
import FourProofP017

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter2027 : ¬NoShared 2027 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p4108673 (by decide +kernel))
    (positive 4 6 p4108673 (by decide +kernel))

theorem span2027 {m : ℕ} (lo : 2027 ≤ m) (hi : m < 2029) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2027
  · simpa only [same] using counter2027
  · exact False.elim (no_prime_in_gap (start:=2028) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2029 : ¬NoShared 2029 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p4116817 (by decide +kernel))
    (positive 3 5 p4116817 (by decide +kernel))

theorem span2029 {m : ℕ} (lo : 2029 ≤ m) (hi : m < 2039) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2029
  · simpa only [same] using counter2029
  · exact False.elim (no_prime_in_gap (start:=2030) (ds:=[2,3,2,19,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2039 : ¬NoShared 2039 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p4157513 (by decide +kernel))
    (positive 3 4 p4157513 (by decide +kernel))

theorem span2039 {m : ℕ} (lo : 2039 ≤ m) (hi : m < 2053) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2039
  · simpa only [same] using counter2039
  · exact False.elim (no_prime_in_gap (start:=2040) (ds:=[2,13,2,3,2,5,2,23,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2053 : ¬NoShared 2053 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p4214807 (by decide +kernel))
    (positive 2 3 p4214807 (by decide +kernel))

theorem span2053 {m : ℕ} (lo : 2053 ≤ m) (hi : m < 2063) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2053
  · simpa only [same] using counter2053
  · exact False.elim (no_prime_in_gap (start:=2054) (ds:=[2,3,2,11,2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2063 : ¬NoShared 2063 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p4255963 (by decide +kernel))
    (positive 7 3 p4255963 (by decide +kernel))

theorem span2063 {m : ℕ} (lo : 2063 ≤ m) (hi : m < 2069) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2063
  · simpa only [same] using counter2063
  · exact False.elim (no_prime_in_gap (start:=2064) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2069 : ¬NoShared 2069 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p4280747 (by decide +kernel))
    (positive 8 3 p4280747 (by decide +kernel))

theorem span2069 {m : ℕ} (lo : 2069 ≤ m) (hi : m < 2081) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2069
  · simpa only [same] using counter2069
  · exact False.elim (no_prime_in_gap (start:=2070) (ds:=[2,19,2,3,2,5,2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2081 : ¬NoShared 2081 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p4330559 (by decide +kernel))
    (positive 2 3 p4330559 (by decide +kernel))

theorem span2081 {m : ℕ} (lo : 2081 ≤ m) (hi : m < 2083) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2081
  · simpa only [same] using counter2081
  · exact False.elim (no_prime_in_gap (start:=2082) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2083 : ¬NoShared 2083 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p4338883 (by decide +kernel))
    (positive 7 3 p4338883 (by decide +kernel))

theorem span2083 {m : ℕ} (lo : 2083 ≤ m) (hi : m < 2087) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2083
  · simpa only [same] using counter2083
  · exact False.elim (no_prime_in_gap (start:=2084) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2087 : ¬NoShared 2087 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p4355567 (by decide +kernel))
    (positive 2 3 p4355567 (by decide +kernel))

theorem span2087 {m : ℕ} (lo : 2087 ≤ m) (hi : m < 2089) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2087
  · simpa only [same] using counter2087
  · exact False.elim (no_prime_in_gap (start:=2088) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2089 : ¬NoShared 2089 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p4363897 (by decide +kernel))
    (positive 3 5 p4363897 (by decide +kernel))

theorem span2089 {m : ℕ} (lo : 2089 ≤ m) (hi : m < 2099) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2089
  · simpa only [same] using counter2089
  · exact False.elim (no_prime_in_gap (start:=2090) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2099 : ¬NoShared 2099 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p4405747 (by decide +kernel))
    (positive 2 6 p4405747 (by decide +kernel))

theorem span2099 {m : ℕ} (lo : 2099 ≤ m) (hi : m < 2111) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2099
  · simpa only [same] using counter2099
  · exact False.elim (no_prime_in_gap (start:=2100) (ds:=[2,11,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2111 : ¬NoShared 2111 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p4456297 (by decide +kernel))
    (positive 3 5 p4456297 (by decide +kernel))

theorem span2111 {m : ℕ} (lo : 2111 ≤ m) (hi : m < 2113) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2111
  · simpa only [same] using counter2111
  · exact False.elim (no_prime_in_gap (start:=2112) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
