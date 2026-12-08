import FourSetWitness
import FourProofP000
import FourProofP001
import FourProofP002
import FourProofP003

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter17 : ¬NoShared 17 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p283 (by decide +kernel))
    (positive 7 3 p283 (by decide +kernel))

theorem span17 {m : ℕ} (lo : 17 ≤ m) (hi : m < 19) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 17
  · simpa only [same] using counter17
  · exact False.elim (no_prime_in_gap (start:=18) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter19 : ¬NoShared 19 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p359 (by decide +kernel))
    (positive 2 3 p359 (by decide +kernel))

theorem span19 {m : ℕ} (lo : 19 ≤ m) (hi : m < 23) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 19
  · simpa only [same] using counter19
  · exact False.elim (no_prime_in_gap (start:=20) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter23 : ¬NoShared 23 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p523 (by decide +kernel))
    (positive 7 3 p523 (by decide +kernel))

theorem span23 {m : ℕ} (lo : 23 ≤ m) (hi : m < 29) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 23
  · simpa only [same] using counter23
  · exact False.elim (no_prime_in_gap (start:=24) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter29 : ¬NoShared 29 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p839 (by decide +kernel))
    (positive 2 3 p839 (by decide +kernel))

theorem span29 {m : ℕ} (lo : 29 ≤ m) (hi : m < 31) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 29
  · simpa only [same] using counter29
  · exact False.elim (no_prime_in_gap (start:=30) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter31 : ¬NoShared 31 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p953 (by decide +kernel))
    (positive 3 4 p953 (by decide +kernel))

theorem span31 {m : ℕ} (lo : 31 ≤ m) (hi : m < 37) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 31
  · simpa only [same] using counter31
  · exact False.elim (no_prime_in_gap (start:=32) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter37 : ¬NoShared 37 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1367 (by decide +kernel))
    (positive 2 3 p1367 (by decide +kernel))

theorem span37 {m : ℕ} (lo : 37 ≤ m) (hi : m < 41) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 37
  · simpa only [same] using counter37
  · exact False.elim (no_prime_in_gap (start:=38) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter41 : ¬NoShared 41 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p1667 (by decide +kernel))
    (positive 8 3 p1667 (by decide +kernel))

theorem span41 {m : ℕ} (lo : 41 ≤ m) (hi : m < 43) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 41
  · simpa only [same] using counter41
  · exact False.elim (no_prime_in_gap (start:=42) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter43 : ¬NoShared 43 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1847 (by decide +kernel))
    (positive 2 3 p1847 (by decide +kernel))

theorem span43 {m : ℕ} (lo : 43 ≤ m) (hi : m < 47) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 43
  · simpa only [same] using counter43
  · exact False.elim (no_prime_in_gap (start:=44) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter47 : ¬NoShared 47 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p2207 (by decide +kernel))
    (positive 2 3 p2207 (by decide +kernel))

theorem span47 {m : ℕ} (lo : 47 ≤ m) (hi : m < 53) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 47
  · simpa only [same] using counter47
  · exact False.elim (no_prime_in_gap (start:=48) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter53 : ¬NoShared 53 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p2803 (by decide +kernel))
    (positive 7 3 p2803 (by decide +kernel))

theorem span53 {m : ℕ} (lo : 53 ≤ m) (hi : m < 59) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 53
  · simpa only [same] using counter53
  · exact False.elim (no_prime_in_gap (start:=54) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter59 : ¬NoShared 59 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p3467 (by decide +kernel))
    (positive 8 3 p3467 (by decide +kernel))

theorem span59 {m : ℕ} (lo : 59 ≤ m) (hi : m < 61) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 59
  · simpa only [same] using counter59
  · exact False.elim (no_prime_in_gap (start:=60) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter61 : ¬NoShared 61 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p3719 (by decide +kernel))
    (positive 2 3 p3719 (by decide +kernel))

theorem span61 {m : ℕ} (lo : 61 ≤ m) (hi : m < 67) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 61
  · simpa only [same] using counter61
  · exact False.elim (no_prime_in_gap (start:=62) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
