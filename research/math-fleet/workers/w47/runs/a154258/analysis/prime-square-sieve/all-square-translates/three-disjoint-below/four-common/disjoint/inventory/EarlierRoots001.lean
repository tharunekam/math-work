import FourSetWitness
import FourProofP004
import FourProofP005
import FourProofP006

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter67 : ¬NoShared 67 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p4483 (by decide +kernel))
    (positive 7 3 p4483 (by decide +kernel))

theorem span67 {m : ℕ} (lo : 67 ≤ m) (hi : m < 71) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 67
  · simpa only [same] using counter67
  · exact False.elim (no_prime_in_gap (start:=68) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter71 : ¬NoShared 71 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p5039 (by decide +kernel))
    (positive 2 3 p5039 (by decide +kernel))

theorem span71 {m : ℕ} (lo : 71 ≤ m) (hi : m < 73) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 71
  · simpa only [same] using counter71
  · exact False.elim (no_prime_in_gap (start:=72) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter73 : ¬NoShared 73 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p5323 (by decide +kernel))
    (positive 7 3 p5323 (by decide +kernel))

theorem span73 {m : ℕ} (lo : 73 ≤ m) (hi : m < 79) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 73
  · simpa only [same] using counter73
  · exact False.elim (no_prime_in_gap (start:=74) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter79 : ¬NoShared 79 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p6217 (by decide +kernel))
    (positive 3 5 p6217 (by decide +kernel))

theorem span79 {m : ℕ} (lo : 79 ≤ m) (hi : m < 83) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 79
  · simpa only [same] using counter79
  · exact False.elim (no_prime_in_gap (start:=80) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter83 : ¬NoShared 83 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p6883 (by decide +kernel))
    (positive 7 3 p6883 (by decide +kernel))

theorem span83 {m : ℕ} (lo : 83 ≤ m) (hi : m < 89) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 83
  · simpa only [same] using counter83
  · exact False.elim (no_prime_in_gap (start:=84) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter89 : ¬NoShared 89 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p7919 (by decide +kernel))
    (positive 2 3 p7919 (by decide +kernel))

theorem span89 {m : ℕ} (lo : 89 ≤ m) (hi : m < 97) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 89
  · simpa only [same] using counter89
  · exact False.elim (no_prime_in_gap (start:=90) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter97 : ¬NoShared 97 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p9403 (by decide +kernel))
    (positive 7 3 p9403 (by decide +kernel))

theorem span97 {m : ℕ} (lo : 97 ≤ m) (hi : m < 101) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 97
  · simpa only [same] using counter97
  · exact False.elim (no_prime_in_gap (start:=98) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter101 : ¬NoShared 101 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p10193 (by decide +kernel))
    (positive 3 4 p10193 (by decide +kernel))

theorem span101 {m : ℕ} (lo : 101 ≤ m) (hi : m < 103) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 101
  · simpa only [same] using counter101
  · exact False.elim (no_prime_in_gap (start:=102) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter103 : ¬NoShared 103 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p10607 (by decide +kernel))
    (positive 2 3 p10607 (by decide +kernel))

theorem span103 {m : ℕ} (lo : 103 ≤ m) (hi : m < 107) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 103
  · simpa only [same] using counter103
  · exact False.elim (no_prime_in_gap (start:=104) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter107 : ¬NoShared 107 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p11447 (by decide +kernel))
    (positive 2 3 p11447 (by decide +kernel))

theorem span107 {m : ℕ} (lo : 107 ≤ m) (hi : m < 109) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 107
  · simpa only [same] using counter107
  · exact False.elim (no_prime_in_gap (start:=108) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter109 : ¬NoShared 109 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p11867 (by decide +kernel))
    (positive 8 3 p11867 (by decide +kernel))

theorem span109 {m : ℕ} (lo : 109 ≤ m) (hi : m < 113) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 109
  · simpa only [same] using counter109
  · exact False.elim (no_prime_in_gap (start:=110) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter113 : ¬NoShared 113 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p12763 (by decide +kernel))
    (positive 7 3 p12763 (by decide +kernel))

theorem span113 {m : ℕ} (lo : 113 ≤ m) (hi : m < 127) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 113
  · simpa only [same] using counter113
  · exact False.elim (no_prime_in_gap (start:=114) (ds:=[2,5,2,3,2,7,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
