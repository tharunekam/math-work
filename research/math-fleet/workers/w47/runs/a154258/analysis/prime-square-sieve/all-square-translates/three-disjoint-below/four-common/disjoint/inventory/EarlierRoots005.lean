import FourSetWitness
import FourProofP009
import FourProofP010

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter331 : ¬NoShared 331 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p109547 (by decide +kernel))
    (positive 8 3 p109547 (by decide +kernel))

theorem span331 {m : ℕ} (lo : 331 ≤ m) (hi : m < 337) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 331
  · simpa only [same] using counter331
  · exact False.elim (no_prime_in_gap (start:=332) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter337 : ¬NoShared 337 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p113567 (by decide +kernel))
    (positive 2 3 p113567 (by decide +kernel))

theorem span337 {m : ℕ} (lo : 337 ≤ m) (hi : m < 347) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 337
  · simpa only [same] using counter337
  · exact False.elim (no_prime_in_gap (start:=338) (ds:=[2,3,2,11,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter347 : ¬NoShared 347 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p120401 (by decide +kernel))
    (positive 3 4 p120401 (by decide +kernel))

theorem span347 {m : ℕ} (lo : 347 ≤ m) (hi : m < 349) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 347
  · simpa only [same] using counter347
  · exact False.elim (no_prime_in_gap (start:=348) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter349 : ¬NoShared 349 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p121787 (by decide +kernel))
    (positive 8 3 p121787 (by decide +kernel))

theorem span349 {m : ℕ} (lo : 349 ≤ m) (hi : m < 353) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 349
  · simpa only [same] using counter349
  · exact False.elim (no_prime_in_gap (start:=350) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter353 : ¬NoShared 353 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p124601 (by decide +kernel))
    (positive 3 4 p124601 (by decide +kernel))

theorem span353 {m : ℕ} (lo : 353 ≤ m) (hi : m < 359) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 353
  · simpa only [same] using counter353
  · exact False.elim (no_prime_in_gap (start:=354) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter359 : ¬NoShared 359 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p128879 (by decide +kernel))
    (positive 2 3 p128879 (by decide +kernel))

theorem span359 {m : ℕ} (lo : 359 ≤ m) (hi : m < 367) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 359
  · simpa only [same] using counter359
  · exact False.elim (no_prime_in_gap (start:=360) (ds:=[2,19,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter367 : ¬NoShared 367 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p134683 (by decide +kernel))
    (positive 7 3 p134683 (by decide +kernel))

theorem span367 {m : ℕ} (lo : 367 ≤ m) (hi : m < 373) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 367
  · simpa only [same] using counter367
  · exact False.elim (no_prime_in_gap (start:=368) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter373 : ¬NoShared 373 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p139123 (by decide +kernel))
    (positive 7 3 p139123 (by decide +kernel))

theorem span373 {m : ℕ} (lo : 373 ≤ m) (hi : m < 379) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 373
  · simpa only [same] using counter373
  · exact False.elim (no_prime_in_gap (start:=374) (ds:=[2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter379 : ¬NoShared 379 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p143617 (by decide +kernel))
    (positive 3 5 p143617 (by decide +kernel))

theorem span379 {m : ℕ} (lo : 379 ≤ m) (hi : m < 383) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 379
  · simpa only [same] using counter379
  · exact False.elim (no_prime_in_gap (start:=380) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter383 : ¬NoShared 383 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p146683 (by decide +kernel))
    (positive 7 3 p146683 (by decide +kernel))

theorem span383 {m : ℕ} (lo : 383 ≤ m) (hi : m < 389) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 383
  · simpa only [same] using counter383
  · exact False.elim (no_prime_in_gap (start:=384) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter389 : ¬NoShared 389 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p151289 (by decide +kernel))
    (positive 9 4 p151289 (by decide +kernel))

theorem span389 {m : ℕ} (lo : 389 ≤ m) (hi : m < 397) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 389
  · simpa only [same] using counter389
  · exact False.elim (no_prime_in_gap (start:=390) (ds:=[2,17,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter397 : ¬NoShared 397 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 5 6 p157543 (by decide +kernel))
    (positive 7 6 p157543 (by decide +kernel))

theorem span397 {m : ℕ} (lo : 397 ≤ m) (hi : m < 401) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 397
  · simpa only [same] using counter397
  · exact False.elim (no_prime_in_gap (start:=398) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
