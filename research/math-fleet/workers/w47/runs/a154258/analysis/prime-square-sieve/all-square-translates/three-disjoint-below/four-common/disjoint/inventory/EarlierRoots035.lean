import FourSetWitness
import FourProofP019

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter2963 : ¬NoShared 2963 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p8779313 (by decide +kernel))
    (positive 4 6 p8779313 (by decide +kernel))

theorem span2963 {m : ℕ} (lo : 2963 ≤ m) (hi : m < 2969) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2963
  · simpa only [same] using counter2963
  · exact False.elim (no_prime_in_gap (start:=2964) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2969 : ¬NoShared 2969 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p8814929 (by decide +kernel))
    (positive 9 4 p8814929 (by decide +kernel))

theorem span2969 {m : ℕ} (lo : 2969 ≤ m) (hi : m < 2971) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2969
  · simpa only [same] using counter2969
  · exact False.elim (no_prime_in_gap (start:=2970) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2971 : ¬NoShared 2971 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p8826833 (by decide +kernel))
    (positive 3 4 p8826833 (by decide +kernel))

theorem span2971 {m : ℕ} (lo : 2971 ≤ m) (hi : m < 2999) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2971
  · simpa only [same] using counter2971
  · exact False.elim (no_prime_in_gap (start:=2972) (ds:=[2,3,2,5,2,13,2,3,2,11,2,19,2,3,2,29,2,7,2,3,2,41,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2999 : ¬NoShared 2999 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p8993977 (by decide +kernel))
    (positive 3 5 p8993977 (by decide +kernel))

theorem span2999 {m : ℕ} (lo : 2999 ≤ m) (hi : m < 3001) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2999
  · simpa only [same] using counter2999
  · exact False.elim (no_prime_in_gap (start:=3000) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3001 : ¬NoShared 3001 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p9005977 (by decide +kernel))
    (positive 3 5 p9005977 (by decide +kernel))

theorem span3001 {m : ℕ} (lo : 3001 ≤ m) (hi : m < 3011) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3001
  · simpa only [same] using counter3001
  · exact False.elim (no_prime_in_gap (start:=3002) (ds:=[2,3,2,5,2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3011 : ¬NoShared 3011 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 6 p9066047 (by decide +kernel))
    (positive 8 6 p9066047 (by decide +kernel))

theorem span3011 {m : ℕ} (lo : 3011 ≤ m) (hi : m < 3019) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3011
  · simpa only [same] using counter3011
  · exact False.elim (no_prime_in_gap (start:=3012) (ds:=[2,23,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3019 : ¬NoShared 3019 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p9114353 (by decide +kernel))
    (positive 3 4 p9114353 (by decide +kernel))

theorem span3019 {m : ℕ} (lo : 3019 ≤ m) (hi : m < 3023) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3019
  · simpa only [same] using counter3019
  · exact False.elim (no_prime_in_gap (start:=3020) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3023 : ¬NoShared 3023 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p9138527 (by decide +kernel))
    (positive 2 3 p9138527 (by decide +kernel))

theorem span3023 {m : ℕ} (lo : 3023 ≤ m) (hi : m < 3037) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3023
  · simpa only [same] using counter3023
  · exact False.elim (no_prime_in_gap (start:=3024) (ds:=[2,5,2,3,2,13,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3037 : ¬NoShared 3037 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p9223307 (by decide +kernel))
    (positive 2 6 p9223307 (by decide +kernel))

theorem span3037 {m : ℕ} (lo : 3037 ≤ m) (hi : m < 3041) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3037
  · simpa only [same] using counter3037
  · exact False.elim (no_prime_in_gap (start:=3038) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3041 : ¬NoShared 3041 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p9247619 (by decide +kernel))
    (positive 2 6 p9247619 (by decide +kernel))

theorem span3041 {m : ℕ} (lo : 3041 ≤ m) (hi : m < 3049) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3041
  · simpa only [same] using counter3041
  · exact False.elim (no_prime_in_gap (start:=3042) (ds:=[2,17,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3049 : ¬NoShared 3049 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p9296387 (by decide +kernel))
    (positive 8 3 p9296387 (by decide +kernel))

theorem span3049 {m : ℕ} (lo : 3049 ≤ m) (hi : m < 3061) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3049
  · simpa only [same] using counter3049
  · exact False.elim (no_prime_in_gap (start:=3050) (ds:=[2,3,2,43,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter3061 : ¬NoShared 3061 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p9369713 (by decide +kernel))
    (positive 3 4 p9369713 (by decide +kernel))

theorem span3061 {m : ℕ} (lo : 3061 ≤ m) (hi : m < 3067) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 3061
  · simpa only [same] using counter3061
  · exact False.elim (no_prime_in_gap (start:=3062) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
