import FourSetWitness
import FourProofP009

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter257 : ¬NoShared 257 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p66047 (by decide +kernel))
    (positive 2 3 p66047 (by decide +kernel))

theorem span257 {m : ℕ} (lo : 257 ≤ m) (hi : m < 263) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 257
  · simpa only [same] using counter257
  · exact False.elim (no_prime_in_gap (start:=258) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter263 : ¬NoShared 263 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p69163 (by decide +kernel))
    (positive 7 3 p69163 (by decide +kernel))

theorem span263 {m : ℕ} (lo : 263 ≤ m) (hi : m < 269) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 263
  · simpa only [same] using counter263
  · exact False.elim (no_prime_in_gap (start:=264) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter269 : ¬NoShared 269 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p72353 (by decide +kernel))
    (positive 3 4 p72353 (by decide +kernel))

theorem span269 {m : ℕ} (lo : 269 ≤ m) (hi : m < 271) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 269
  · simpa only [same] using counter269
  · exact False.elim (no_prime_in_gap (start:=270) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter271 : ¬NoShared 271 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p73433 (by decide +kernel))
    (positive 3 4 p73433 (by decide +kernel))

theorem span271 {m : ℕ} (lo : 271 ≤ m) (hi : m < 277) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 271
  · simpa only [same] using counter271
  · exact False.elim (no_prime_in_gap (start:=272) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter277 : ¬NoShared 277 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p76697 (by decide +kernel))
    (positive 9 4 p76697 (by decide +kernel))

theorem span277 {m : ℕ} (lo : 277 ≤ m) (hi : m < 281) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 277
  · simpa only [same] using counter277
  · exact False.elim (no_prime_in_gap (start:=278) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter281 : ¬NoShared 281 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p78929 (by decide +kernel))
    (positive 9 4 p78929 (by decide +kernel))

theorem span281 {m : ℕ} (lo : 281 ≤ m) (hi : m < 283) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 281
  · simpa only [same] using counter281
  · exact False.elim (no_prime_in_gap (start:=282) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter283 : ¬NoShared 283 :=
  overlap (k:=1) (l:=3) (by decide +kernel)
    (positive 12 4 p79939 (by decide +kernel))
    (positive 6 7 p79939 (by decide +kernel))

theorem span283 {m : ℕ} (lo : 283 ≤ m) (hi : m < 293) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 283
  · simpa only [same] using counter283
  · exact False.elim (no_prime_in_gap (start:=284) (ds:=[2,3,2,7,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter293 : ¬NoShared 293 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p85847 (by decide +kernel))
    (positive 2 3 p85847 (by decide +kernel))

theorem span293 {m : ℕ} (lo : 293 ≤ m) (hi : m < 307) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 293
  · simpa only [same] using counter293
  · exact False.elim (no_prime_in_gap (start:=294) (ds:=[2,5,2,3,2,13,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter307 : ¬NoShared 307 :=
  overlap (k:=1) (l:=3) (by decide +kernel)
    (positive 12 4 p94099 (by decide +kernel))
    (positive 6 7 p94099 (by decide +kernel))

theorem span307 {m : ℕ} (lo : 307 ≤ m) (hi : m < 311) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 307
  · simpa only [same] using counter307
  · exact False.elim (no_prime_in_gap (start:=308) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter311 : ¬NoShared 311 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p96697 (by decide +kernel))
    (positive 3 5 p96697 (by decide +kernel))

theorem span311 {m : ℕ} (lo : 311 ≤ m) (hi : m < 313) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 311
  · simpa only [same] using counter311
  · exact False.elim (no_prime_in_gap (start:=312) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter313 : ¬NoShared 313 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p97967 (by decide +kernel))
    (positive 2 3 p97967 (by decide +kernel))

theorem span313 {m : ℕ} (lo : 313 ≤ m) (hi : m < 317) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 313
  · simpa only [same] using counter313
  · exact False.elim (no_prime_in_gap (start:=314) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter317 : ¬NoShared 317 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p100483 (by decide +kernel))
    (positive 7 3 p100483 (by decide +kernel))

theorem span317 {m : ℕ} (lo : 317 ≤ m) (hi : m < 331) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 317
  · simpa only [same] using counter317
  · exact False.elim (no_prime_in_gap (start:=318) (ds:=[2,11,2,3,2,17,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
