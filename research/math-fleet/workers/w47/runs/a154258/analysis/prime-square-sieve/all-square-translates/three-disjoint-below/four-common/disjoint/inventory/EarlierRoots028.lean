import FourSetWitness
import FourProofP017

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter2309 : ¬NoShared 2309 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p5331479 (by decide +kernel))
    (positive 2 3 p5331479 (by decide +kernel))

theorem span2309 {m : ℕ} (lo : 2309 ≤ m) (hi : m < 2311) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2309
  · simpa only [same] using counter2309
  · exact False.elim (no_prime_in_gap (start:=2310) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2311 : ¬NoShared 2311 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p5340707 (by decide +kernel))
    (positive 8 3 p5340707 (by decide +kernel))

theorem span2311 {m : ℕ} (lo : 2311 ≤ m) (hi : m < 2333) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2311
  · simpa only [same] using counter2311
  · exact False.elim (no_prime_in_gap (start:=2312) (ds:=[2,3,2,5,2,7,2,3,2,11,2,23,2,3,2,13,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2333 : ¬NoShared 2333 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 8 p5442449 (by decide +kernel))
    (positive 3 8 p5442449 (by decide +kernel))

theorem span2333 {m : ℕ} (lo : 2333 ≤ m) (hi : m < 2339) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2333
  · simpa only [same] using counter2333
  · exact False.elim (no_prime_in_gap (start:=2334) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2339 : ¬NoShared 2339 :=
  overlap (k:=1) (l:=3) (by decide +kernel)
    (positive 12 4 p5470771 (by decide +kernel))
    (positive 6 7 p5470771 (by decide +kernel))

theorem span2339 {m : ℕ} (lo : 2339 ≤ m) (hi : m < 2341) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2339
  · simpa only [same] using counter2339
  · exact False.elim (no_prime_in_gap (start:=2340) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2341 : ¬NoShared 2341 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p5480249 (by decide +kernel))
    (positive 9 4 p5480249 (by decide +kernel))

theorem span2341 {m : ℕ} (lo : 2341 ≤ m) (hi : m < 2347) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2341
  · simpa only [same] using counter2341
  · exact False.elim (no_prime_in_gap (start:=2342) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2347 : ¬NoShared 2347 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p5508401 (by decide +kernel))
    (positive 3 4 p5508401 (by decide +kernel))

theorem span2347 {m : ℕ} (lo : 2347 ≤ m) (hi : m < 2351) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2347
  · simpa only [same] using counter2347
  · exact False.elim (no_prime_in_gap (start:=2348) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2351 : ¬NoShared 2351 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p5527147 (by decide +kernel))
    (positive 2 6 p5527147 (by decide +kernel))

theorem span2351 {m : ℕ} (lo : 2351 ≤ m) (hi : m < 2357) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2351
  · simpa only [same] using counter2351
  · exact False.elim (no_prime_in_gap (start:=2352) (ds:=[2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2357 : ¬NoShared 2357 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p5555387 (by decide +kernel))
    (positive 2 6 p5555387 (by decide +kernel))

theorem span2357 {m : ℕ} (lo : 2357 ≤ m) (hi : m < 2371) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2357
  · simpa only [same] using counter2357
  · exact False.elim (no_prime_in_gap (start:=2358) (ds:=[2,7,2,3,2,17,2,5,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2371 : ¬NoShared 2371 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p5621617 (by decide +kernel))
    (positive 3 5 p5621617 (by decide +kernel))

theorem span2371 {m : ℕ} (lo : 2371 ≤ m) (hi : m < 2377) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2371
  · simpa only [same] using counter2371
  · exact False.elim (no_prime_in_gap (start:=2372) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2377 : ¬NoShared 2377 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p5650121 (by decide +kernel))
    (positive 3 4 p5650121 (by decide +kernel))

theorem span2377 {m : ℕ} (lo : 2377 ≤ m) (hi : m < 2381) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2377
  · simpa only [same] using counter2377
  · exact False.elim (no_prime_in_gap (start:=2378) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2381 : ¬NoShared 2381 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p5669159 (by decide +kernel))
    (positive 2 3 p5669159 (by decide +kernel))

theorem span2381 {m : ℕ} (lo : 2381 ≤ m) (hi : m < 2383) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2381
  · simpa only [same] using counter2381
  · exact False.elim (no_prime_in_gap (start:=2382) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2383 : ¬NoShared 2383 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p5678627 (by decide +kernel))
    (positive 2 6 p5678627 (by decide +kernel))

theorem span2383 {m : ℕ} (lo : 2383 ≤ m) (hi : m < 2389) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2383
  · simpa only [same] using counter2383
  · exact False.elim (no_prime_in_gap (start:=2384) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
