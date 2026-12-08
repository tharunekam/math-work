import FourSetWitness
import FourProofP010
import FourProofP011

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter401 : ¬NoShared 401 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p160739 (by decide +kernel))
    (positive 2 6 p160739 (by decide +kernel))

theorem span401 {m : ℕ} (lo : 401 ≤ m) (hi : m < 409) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 401
  · simpa only [same] using counter401
  · exact False.elim (no_prime_in_gap (start:=402) (ds:=[2,13,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter409 : ¬NoShared 409 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p167267 (by decide +kernel))
    (positive 8 3 p167267 (by decide +kernel))

theorem span409 {m : ℕ} (lo : 409 ≤ m) (hi : m < 419) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 409
  · simpa only [same] using counter409
  · exact False.elim (no_prime_in_gap (start:=410) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter419 : ¬NoShared 419 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p175499 (by decide +kernel))
    (positive 2 6 p175499 (by decide +kernel))

theorem span419 {m : ℕ} (lo : 419 ≤ m) (hi : m < 421) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 419
  · simpa only [same] using counter419
  · exact False.elim (no_prime_in_gap (start:=420) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter421 : ¬NoShared 421 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p177239 (by decide +kernel))
    (positive 2 3 p177239 (by decide +kernel))

theorem span421 {m : ℕ} (lo : 421 ≤ m) (hi : m < 431) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 421
  · simpa only [same] using counter421
  · exact False.elim (no_prime_in_gap (start:=422) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter431 : ¬NoShared 431 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p185753 (by decide +kernel))
    (positive 3 4 p185753 (by decide +kernel))

theorem span431 {m : ℕ} (lo : 431 ≤ m) (hi : m < 433) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 431
  · simpa only [same] using counter431
  · exact False.elim (no_prime_in_gap (start:=432) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter433 : ¬NoShared 433 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p187433 (by decide +kernel))
    (positive 4 6 p187433 (by decide +kernel))

theorem span433 {m : ℕ} (lo : 433 ≤ m) (hi : m < 439) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 433
  · simpa only [same] using counter433
  · exact False.elim (no_prime_in_gap (start:=434) (ds:=[2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter439 : ¬NoShared 439 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p192697 (by decide +kernel))
    (positive 3 5 p192697 (by decide +kernel))

theorem span439 {m : ℕ} (lo : 439 ≤ m) (hi : m < 443) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 439
  · simpa only [same] using counter439
  · exact False.elim (no_prime_in_gap (start:=440) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter443 : ¬NoShared 443 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p196247 (by decide +kernel))
    (positive 2 3 p196247 (by decide +kernel))

theorem span443 {m : ℕ} (lo : 443 ≤ m) (hi : m < 449) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 443
  · simpa only [same] using counter443
  · exact False.elim (no_prime_in_gap (start:=444) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter449 : ¬NoShared 449 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p201599 (by decide +kernel))
    (positive 2 3 p201599 (by decide +kernel))

theorem span449 {m : ℕ} (lo : 449 ≤ m) (hi : m < 457) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 449
  · simpa only [same] using counter449
  · exact False.elim (no_prime_in_gap (start:=450) (ds:=[2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter457 : ¬NoShared 457 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p208843 (by decide +kernel))
    (positive 7 3 p208843 (by decide +kernel))

theorem span457 {m : ℕ} (lo : 457 ≤ m) (hi : m < 461) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 457
  · simpa only [same] using counter457
  · exact False.elim (no_prime_in_gap (start:=458) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter461 : ¬NoShared 461 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p212507 (by decide +kernel))
    (positive 8 3 p212507 (by decide +kernel))

theorem span461 {m : ℕ} (lo : 461 ≤ m) (hi : m < 463) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 461
  · simpa only [same] using counter461
  · exact False.elim (no_prime_in_gap (start:=462) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter463 : ¬NoShared 463 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p214363 (by decide +kernel))
    (positive 7 3 p214363 (by decide +kernel))

theorem span463 {m : ℕ} (lo : 463 ≤ m) (hi : m < 467) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 463
  · simpa only [same] using counter463
  · exact False.elim (no_prime_in_gap (start:=464) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
