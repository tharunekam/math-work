import FourSetWitness
import FourProofP019

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter3187 : ¬NoShared 3187 :=
  overlap (k:=1) (l:=3) (by decide +kernel)
    (positive 12 4 p10156819 (by decide +kernel))
    (positive 6 7 p10156819 (by decide +kernel))

theorem span3187 {m : ℕ} (lo : 3187 ≤ m) (hi : m < 3191) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3187
  · simpa only [same] using counter3187
  · exact False.elim (no_prime_in_gap (start:=3188) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3191 : ¬NoShared 3191 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p10182427 (by decide +kernel))
    (positive 2 6 p10182427 (by decide +kernel))

theorem span3191 {m : ℕ} (lo : 3191 ≤ m) (hi : m < 3203) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3191
  · simpa only [same] using counter3191
  · exact False.elim (no_prime_in_gap (start:=3192) (ds:=[2,31,2,3,2,23,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3203 : ¬NoShared 3203 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p10259203 (by decide +kernel))
    (positive 7 3 p10259203 (by decide +kernel))

theorem span3203 {m : ℕ} (lo : 3203 ≤ m) (hi : m < 3209) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3203
  · simpa only [same] using counter3203
  · exact False.elim (no_prime_in_gap (start:=3204) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3209 : ¬NoShared 3209 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p10297667 (by decide +kernel))
    (positive 8 3 p10297667 (by decide +kernel))

theorem span3209 {m : ℕ} (lo : 3209 ≤ m) (hi : m < 3217) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3209
  · simpa only [same] using counter3209
  · exact False.elim (no_prime_in_gap (start:=3210) (ds:=[2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3217 : ¬NoShared 3217 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p10349083 (by decide +kernel))
    (positive 7 3 p10349083 (by decide +kernel))

theorem span3217 {m : ℕ} (lo : 3217 ≤ m) (hi : m < 3221) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3217
  · simpa only [same] using counter3217
  · exact False.elim (no_prime_in_gap (start:=3218) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3221 : ¬NoShared 3221 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p10374839 (by decide +kernel))
    (positive 2 3 p10374839 (by decide +kernel))

theorem span3221 {m : ℕ} (lo : 3221 ≤ m) (hi : m < 3229) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3221
  · simpa only [same] using counter3221
  · exact False.elim (no_prime_in_gap (start:=3222) (ds:=[2,11,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3229 : ¬NoShared 3229 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p10426417 (by decide +kernel))
    (positive 3 5 p10426417 (by decide +kernel))

theorem span3229 {m : ℕ} (lo : 3229 ≤ m) (hi : m < 3251) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3229
  · simpa only [same] using counter3229
  · exact False.elim (no_prime_in_gap (start:=3230) (ds:=[2,3,2,53,2,5,2,3,2,41,2,7,2,3,2,5,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3251 : ¬NoShared 3251 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p10568993 (by decide +kernel))
    (positive 3 4 p10568993 (by decide +kernel))

theorem span3251 {m : ℕ} (lo : 3251 ≤ m) (hi : m < 3253) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3251
  · simpa only [same] using counter3251
  · exact False.elim (no_prime_in_gap (start:=3252) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3253 : ¬NoShared 3253 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p10581953 (by decide +kernel))
    (positive 4 6 p10581953 (by decide +kernel))

theorem span3253 {m : ℕ} (lo : 3253 ≤ m) (hi : m < 3257) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3253
  · simpa only [same] using counter3253
  · exact False.elim (no_prime_in_gap (start:=3254) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
