import FourSetWitness
import FourProofP019

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter3067 : ¬NoShared 3067 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p9406483 (by decide +kernel))
    (positive 7 3 p9406483 (by decide +kernel))

theorem span3067 {m : ℕ} (lo : 3067 ≤ m) (hi : m < 3079) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3067
  · simpa only [same] using counter3067
  · exact False.elim (no_prime_in_gap (start:=3068) (ds:=[2,3,2,37,2,7,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3079 : ¬NoShared 3079 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p9480239 (by decide +kernel))
    (positive 2 3 p9480239 (by decide +kernel))

theorem span3079 {m : ℕ} (lo : 3079 ≤ m) (hi : m < 3083) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3079
  · simpa only [same] using counter3079
  · exact False.elim (no_prime_in_gap (start:=3080) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3083 : ¬NoShared 3083 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 5 6 p9504823 (by decide +kernel))
    (positive 7 6 p9504823 (by decide +kernel))

theorem span3083 {m : ℕ} (lo : 3083 ≤ m) (hi : m < 3089) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3083
  · simpa only [same] using counter3083
  · exact False.elim (no_prime_in_gap (start:=3084) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3089 : ¬NoShared 3089 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p9541919 (by decide +kernel))
    (positive 2 3 p9541919 (by decide +kernel))

theorem span3089 {m : ℕ} (lo : 3089 ≤ m) (hi : m < 3109) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3089
  · simpa only [same] using counter3089
  · exact False.elim (no_prime_in_gap (start:=3090) (ds:=[2,11,2,3,2,5,2,19,2,3,2,7,2,29,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3109 : ¬NoShared 3109 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p9665827 (by decide +kernel))
    (positive 2 6 p9665827 (by decide +kernel))

theorem span3109 {m : ℕ} (lo : 3109 ≤ m) (hi : m < 3119) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3109
  · simpa only [same] using counter3109
  · exact False.elim (no_prime_in_gap (start:=3110) (ds:=[2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3119 : ¬NoShared 3119 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p9728153 (by decide +kernel))
    (positive 3 4 p9728153 (by decide +kernel))

theorem span3119 {m : ℕ} (lo : 3119 ≤ m) (hi : m < 3121) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3119
  · simpa only [same] using counter3119
  · exact False.elim (no_prime_in_gap (start:=3120) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3121 : ¬NoShared 3121 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p9740639 (by decide +kernel))
    (positive 2 3 p9740639 (by decide +kernel))

theorem span3121 {m : ℕ} (lo : 3121 ≤ m) (hi : m < 3137) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3121
  · simpa only [same] using counter3121
  · exact False.elim (no_prime_in_gap (start:=3122) (ds:=[2,3,2,5,2,53,2,3,2,31,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3137 : ¬NoShared 3137 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p9840763 (by decide +kernel))
    (positive 7 3 p9840763 (by decide +kernel))

theorem span3137 {m : ℕ} (lo : 3137 ≤ m) (hi : m < 3163) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3137
  · simpa only [same] using counter3137
  · exact False.elim (no_prime_in_gap (start:=3138) (ds:=[2,43,2,3,2,7,2,5,2,3,2,47,2,23,2,3,2,5,2,7,2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3163 : ¬NoShared 3163 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p10004513 (by decide +kernel))
    (positive 4 6 p10004513 (by decide +kernel))

theorem span3163 {m : ℕ} (lo : 3163 ≤ m) (hi : m < 3167) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3163
  · simpa only [same] using counter3163
  · exact False.elim (no_prime_in_gap (start:=3164) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3167 : ¬NoShared 3167 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p10029883 (by decide +kernel))
    (positive 7 3 p10029883 (by decide +kernel))

theorem span3167 {m : ℕ} (lo : 3167 ≤ m) (hi : m < 3169) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3167
  · simpa only [same] using counter3167
  · exact False.elim (no_prime_in_gap (start:=3168) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3169 : ¬NoShared 3169 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p10042553 (by decide +kernel))
    (positive 3 4 p10042553 (by decide +kernel))

theorem span3169 {m : ℕ} (lo : 3169 ≤ m) (hi : m < 3181) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3169
  · simpa only [same] using counter3169
  · exact False.elim (no_prime_in_gap (start:=3170) (ds:=[2,3,2,19,2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3181 : ¬NoShared 3181 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p10118753 (by decide +kernel))
    (positive 3 4 p10118753 (by decide +kernel))

theorem span3181 {m : ℕ} (lo : 3181 ≤ m) (hi : m < 3187) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3181
  · simpa only [same] using counter3181
  · exact False.elim (no_prime_in_gap (start:=3182) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
