import FourSetWitness
import FourProofP014

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter967 : ¬NoShared 967 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 5 6 p935023 (by decide +kernel))
    (positive 7 6 p935023 (by decide +kernel))

theorem span967 {m : ℕ} (lo : 967 ≤ m) (hi : m < 971) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 967
  · simpa only [same] using counter967
  · exact False.elim (no_prime_in_gap (start:=968) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter971 : ¬NoShared 971 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p942827 (by decide +kernel))
    (positive 8 3 p942827 (by decide +kernel))

theorem span971 {m : ℕ} (lo : 971 ≤ m) (hi : m < 977) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 971
  · simpa only [same] using counter971
  · exact False.elim (no_prime_in_gap (start:=972) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter977 : ¬NoShared 977 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p954497 (by decide +kernel))
    (positive 9 4 p954497 (by decide +kernel))

theorem span977 {m : ℕ} (lo : 977 ≤ m) (hi : m < 983) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 977
  · simpa only [same] using counter977
  · exact False.elim (no_prime_in_gap (start:=978) (ds:=[2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter983 : ¬NoShared 983 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p966257 (by decide +kernel))
    (positive 9 4 p966257 (by decide +kernel))

theorem span983 {m : ℕ} (lo : 983 ≤ m) (hi : m < 991) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 983
  · simpa only [same] using counter983
  · exact False.elim (no_prime_in_gap (start:=984) (ds:=[2,5,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter991 : ¬NoShared 991 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p982067 (by decide +kernel))
    (positive 8 3 p982067 (by decide +kernel))

theorem span991 {m : ℕ} (lo : 991 ≤ m) (hi : m < 997) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 991
  · simpa only [same] using counter991
  · exact False.elim (no_prime_in_gap (start:=992) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter997 : ¬NoShared 997 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p993977 (by decide +kernel))
    (positive 9 4 p993977 (by decide +kernel))

theorem span997 {m : ℕ} (lo : 997 ≤ m) (hi : m < 1009) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 997
  · simpa only [same] using counter997
  · exact False.elim (no_prime_in_gap (start:=998) (ds:=[2,3,2,7,2,17,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1009 : ¬NoShared 1009 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p1018057 (by decide +kernel))
    (positive 3 5 p1018057 (by decide +kernel))

theorem span1009 {m : ℕ} (lo : 1009 ≤ m) (hi : m < 1013) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1009
  · simpa only [same] using counter1009
  · exact False.elim (no_prime_in_gap (start:=1010) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1013 : ¬NoShared 1013 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1026167 (by decide +kernel))
    (positive 2 3 p1026167 (by decide +kernel))

theorem span1013 {m : ℕ} (lo : 1013 ≤ m) (hi : m < 1019) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1013
  · simpa only [same] using counter1013
  · exact False.elim (no_prime_in_gap (start:=1014) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1019 : ¬NoShared 1019 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p1038337 (by decide +kernel))
    (positive 3 5 p1038337 (by decide +kernel))

theorem span1019 {m : ℕ} (lo : 1019 ≤ m) (hi : m < 1021) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1019
  · simpa only [same] using counter1019
  · exact False.elim (no_prime_in_gap (start:=1020) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1021 : ¬NoShared 1021 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1042439 (by decide +kernel))
    (positive 2 3 p1042439 (by decide +kernel))

theorem span1021 {m : ℕ} (lo : 1021 ≤ m) (hi : m < 1031) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1021
  · simpa only [same] using counter1021
  · exact False.elim (no_prime_in_gap (start:=1022) (ds:=[2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1031 : ¬NoShared 1031 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p1062947 (by decide +kernel))
    (positive 8 3 p1062947 (by decide +kernel))

theorem span1031 {m : ℕ} (lo : 1031 ≤ m) (hi : m < 1033) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1031
  · simpa only [same] using counter1031
  · exact False.elim (no_prime_in_gap (start:=1032) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1033 : ¬NoShared 1033 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p1067083 (by decide +kernel))
    (positive 7 3 p1067083 (by decide +kernel))

theorem span1033 {m : ℕ} (lo : 1033 ≤ m) (hi : m < 1039) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1033
  · simpa only [same] using counter1033
  · exact False.elim (no_prime_in_gap (start:=1034) (ds:=[2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
