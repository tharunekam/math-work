import FourSetWitness
import FourProofP011

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter467 : ¬NoShared 467 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p218087 (by decide +kernel))
    (positive 2 3 p218087 (by decide +kernel))

theorem span467 {m : ℕ} (lo : 467 ≤ m) (hi : m < 479) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 467
  · simpa only [same] using counter467
  · exact False.elim (no_prime_in_gap (start:=468) (ds:=[2,7,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter479 : ¬NoShared 479 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p229433 (by decide +kernel))
    (positive 3 4 p229433 (by decide +kernel))

theorem span479 {m : ℕ} (lo : 479 ≤ m) (hi : m < 487) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 479
  · simpa only [same] using counter479
  · exact False.elim (no_prime_in_gap (start:=480) (ds:=[2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter487 : ¬NoShared 487 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p237163 (by decide +kernel))
    (positive 7 3 p237163 (by decide +kernel))

theorem span487 {m : ℕ} (lo : 487 ≤ m) (hi : m < 491) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 487
  · simpa only [same] using counter487
  · exact False.elim (no_prime_in_gap (start:=488) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter491 : ¬NoShared 491 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p241079 (by decide +kernel))
    (positive 2 3 p241079 (by decide +kernel))

theorem span491 {m : ℕ} (lo : 491 ≤ m) (hi : m < 499) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 491
  · simpa only [same] using counter491
  · exact False.elim (no_prime_in_gap (start:=492) (ds:=[2,17,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter499 : ¬NoShared 499 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p248987 (by decide +kernel))
    (positive 8 3 p248987 (by decide +kernel))

theorem span499 {m : ℕ} (lo : 499 ≤ m) (hi : m < 503) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 499
  · simpa only [same] using counter499
  · exact False.elim (no_prime_in_gap (start:=500) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter503 : ¬NoShared 503 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p253003 (by decide +kernel))
    (positive 7 3 p253003 (by decide +kernel))

theorem span503 {m : ℕ} (lo : 503 ≤ m) (hi : m < 509) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 503
  · simpa only [same] using counter503
  · exact False.elim (no_prime_in_gap (start:=504) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter509 : ¬NoShared 509 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p259019 (by decide +kernel))
    (positive 2 6 p259019 (by decide +kernel))

theorem span509 {m : ℕ} (lo : 509 ≤ m) (hi : m < 521) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 509
  · simpa only [same] using counter509
  · exact False.elim (no_prime_in_gap (start:=510) (ds:=[2,7,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter521 : ¬NoShared 521 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p271409 (by decide +kernel))
    (positive 9 4 p271409 (by decide +kernel))

theorem span521 {m : ℕ} (lo : 521 ≤ m) (hi : m < 523) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 521
  · simpa only [same] using counter521
  · exact False.elim (no_prime_in_gap (start:=522) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter523 : ¬NoShared 523 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p273527 (by decide +kernel))
    (positive 2 3 p273527 (by decide +kernel))

theorem span523 {m : ℕ} (lo : 523 ≤ m) (hi : m < 541) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 523
  · simpa only [same] using counter523
  · exact False.elim (no_prime_in_gap (start:=524) (ds:=[2,3,2,17,2,23,2,3,2,13,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter541 : ¬NoShared 541 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p292679 (by decide +kernel))
    (positive 2 3 p292679 (by decide +kernel))

theorem span541 {m : ℕ} (lo : 541 ≤ m) (hi : m < 547) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 541
  · simpa only [same] using counter541
  · exact False.elim (no_prime_in_gap (start:=542) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter547 : ¬NoShared 547 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p299147 (by decide +kernel))
    (positive 2 6 p299147 (by decide +kernel))

theorem span547 {m : ℕ} (lo : 547 ≤ m) (hi : m < 557) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 547
  · simpa only [same] using counter547
  · exact False.elim (no_prime_in_gap (start:=548) (ds:=[2,3,2,19,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter557 : ¬NoShared 557 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p310243 (by decide +kernel))
    (positive 7 3 p310243 (by decide +kernel))

theorem span557 {m : ℕ} (lo : 557 ≤ m) (hi : m < 563) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 557
  · simpa only [same] using counter557
  · exact False.elim (no_prime_in_gap (start:=558) (ds:=[2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
