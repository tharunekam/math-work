import FourSetWitness
import FourProofP017

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter2221 : ¬NoShared 2221 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p4932827 (by decide +kernel))
    (positive 8 3 p4932827 (by decide +kernel))

theorem span2221 {m : ℕ} (lo : 2221 ≤ m) (hi : m < 2237) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2221
  · simpa only [same] using counter2221
  · exact False.elim (no_prime_in_gap (start:=2222) (ds:=[2,3,2,5,2,17,2,3,2,23,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2237 : ¬NoShared 2237 :=
  overlap (k:=1) (l:=3) (by decide +kernel)
    (positive 12 4 p5004019 (by decide +kernel))
    (positive 6 7 p5004019 (by decide +kernel))

theorem span2237 {m : ℕ} (lo : 2237 ≤ m) (hi : m < 2239) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2237
  · simpa only [same] using counter2237
  · exact False.elim (no_prime_in_gap (start:=2238) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2239 : ¬NoShared 2239 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p5013119 (by decide +kernel))
    (positive 2 3 p5013119 (by decide +kernel))

theorem span2239 {m : ℕ} (lo : 2239 ≤ m) (hi : m < 2243) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2239
  · simpa only [same] using counter2239
  · exact False.elim (no_prime_in_gap (start:=2240) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2243 : ¬NoShared 2243 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p5031041 (by decide +kernel))
    (positive 3 4 p5031041 (by decide +kernel))

theorem span2243 {m : ℕ} (lo : 2243 ≤ m) (hi : m < 2251) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2243
  · simpa only [same] using counter2243
  · exact False.elim (no_prime_in_gap (start:=2244) (ds:=[2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2251 : ¬NoShared 2251 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p5066993 (by decide +kernel))
    (positive 3 4 p5066993 (by decide +kernel))

theorem span2251 {m : ℕ} (lo : 2251 ≤ m) (hi : m < 2267) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2251
  · simpa only [same] using counter2251
  · exact False.elim (no_prime_in_gap (start:=2252) (ds:=[2,3,2,5,2,37,2,3,2,7,2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2267 : ¬NoShared 2267 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p5139257 (by decide +kernel))
    (positive 9 4 p5139257 (by decide +kernel))

theorem span2267 {m : ℕ} (lo : 2267 ≤ m) (hi : m < 2269) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2267
  · simpa only [same] using counter2267
  · exact False.elim (no_prime_in_gap (start:=2268) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2269 : ¬NoShared 2269 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p5148359 (by decide +kernel))
    (positive 2 3 p5148359 (by decide +kernel))

theorem span2269 {m : ℕ} (lo : 2269 ≤ m) (hi : m < 2273) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2269
  · simpa only [same] using counter2269
  · exact False.elim (no_prime_in_gap (start:=2270) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2273 : ¬NoShared 2273 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p5166527 (by decide +kernel))
    (positive 2 3 p5166527 (by decide +kernel))

theorem span2273 {m : ℕ} (lo : 2273 ≤ m) (hi : m < 2281) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2273
  · simpa only [same] using counter2273
  · exact False.elim (no_prime_in_gap (start:=2274) (ds:=[2,5,2,3,2,43,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2281 : ¬NoShared 2281 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p5202907 (by decide +kernel))
    (positive 2 6 p5202907 (by decide +kernel))

theorem span2281 {m : ℕ} (lo : 2281 ≤ m) (hi : m < 2287) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2281
  · simpa only [same] using counter2281
  · exact False.elim (no_prime_in_gap (start:=2282) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2287 : ¬NoShared 2287 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p5230367 (by decide +kernel))
    (positive 2 3 p5230367 (by decide +kernel))

theorem span2287 {m : ℕ} (lo : 2287 ≤ m) (hi : m < 2293) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2287
  · simpa only [same] using counter2287
  · exact False.elim (no_prime_in_gap (start:=2288) (ds:=[2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2293 : ¬NoShared 2293 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p5257793 (by decide +kernel))
    (positive 4 6 p5257793 (by decide +kernel))

theorem span2293 {m : ℕ} (lo : 2293 ≤ m) (hi : m < 2297) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2293
  · simpa only [same] using counter2293
  · exact False.elim (no_prime_in_gap (start:=2294) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2297 : ¬NoShared 2297 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p5276207 (by decide +kernel))
    (positive 2 3 p5276207 (by decide +kernel))

theorem span2297 {m : ℕ} (lo : 2297 ≤ m) (hi : m < 2309) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2297
  · simpa only [same] using counter2297
  · exact False.elim (no_prime_in_gap (start:=2298) (ds:=[2,11,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
