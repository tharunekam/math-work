import FourSetWitness
import FourProofP017

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter2113 : ¬NoShared 2113 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p4464767 (by decide +kernel))
    (positive 2 3 p4464767 (by decide +kernel))

theorem span2113 {m : ℕ} (lo : 2113 ≤ m) (hi : m < 2129) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2113
  · simpa only [same] using counter2113
  · exact False.elim (no_prime_in_gap (start:=2114) (ds:=[2,3,2,29,2,13,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2129 : ¬NoShared 2129 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p4532639 (by decide +kernel))
    (positive 2 3 p4532639 (by decide +kernel))

theorem span2129 {m : ℕ} (lo : 2129 ≤ m) (hi : m < 2131) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2129
  · simpa only [same] using counter2129
  · exact False.elim (no_prime_in_gap (start:=2130) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2131 : ¬NoShared 2131 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p4541153 (by decide +kernel))
    (positive 3 4 p4541153 (by decide +kernel))

theorem span2131 {m : ℕ} (lo : 2131 ≤ m) (hi : m < 2137) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2131
  · simpa only [same] using counter2131
  · exact False.elim (no_prime_in_gap (start:=2132) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2137 : ¬NoShared 2137 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p4566767 (by decide +kernel))
    (positive 2 3 p4566767 (by decide +kernel))

theorem span2137 {m : ℕ} (lo : 2137 ≤ m) (hi : m < 2141) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2137
  · simpa only [same] using counter2137
  · exact False.elim (no_prime_in_gap (start:=2138) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2141 : ¬NoShared 2141 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p4583867 (by decide +kernel))
    (positive 8 3 p4583867 (by decide +kernel))

theorem span2141 {m : ℕ} (lo : 2141 ≤ m) (hi : m < 2143) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2141
  · simpa only [same] using counter2141
  · exact False.elim (no_prime_in_gap (start:=2142) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2143 : ¬NoShared 2143 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 8 p4592009 (by decide +kernel))
    (positive 3 8 p4592009 (by decide +kernel))

theorem span2143 {m : ℕ} (lo : 2143 ≤ m) (hi : m < 2153) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2143
  · simpa only [same] using counter2143
  · exact False.elim (no_prime_in_gap (start:=2144) (ds:=[2,3,2,19,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2153 : ¬NoShared 2153 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p4635403 (by decide +kernel))
    (positive 7 3 p4635403 (by decide +kernel))

theorem span2153 {m : ℕ} (lo : 2153 ≤ m) (hi : m < 2161) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2153
  · simpa only [same] using counter2153
  · exact False.elim (no_prime_in_gap (start:=2154) (ds:=[2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2161 : ¬NoShared 2161 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p4669913 (by decide +kernel))
    (positive 3 4 p4669913 (by decide +kernel))

theorem span2161 {m : ℕ} (lo : 2161 ≤ m) (hi : m < 2179) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2161
  · simpa only [same] using counter2161
  · exact False.elim (no_prime_in_gap (start:=2162) (ds:=[2,3,2,5,2,11,2,3,2,13,2,41,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2179 : ¬NoShared 2179 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p4748039 (by decide +kernel))
    (positive 2 3 p4748039 (by decide +kernel))

theorem span2179 {m : ℕ} (lo : 2179 ≤ m) (hi : m < 2203) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2179
  · simpa only [same] using counter2179
  · exact False.elim (no_prime_in_gap (start:=2180) (ds:=[2,3,2,37,2,5,2,3,2,11,2,7,2,3,2,5,2,13,2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2203 : ¬NoShared 2203 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p4853203 (by decide +kernel))
    (positive 7 3 p4853203 (by decide +kernel))

theorem span2203 {m : ℕ} (lo : 2203 ≤ m) (hi : m < 2207) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2203
  · simpa only [same] using counter2203
  · exact False.elim (no_prime_in_gap (start:=2204) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2207 : ¬NoShared 2207 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p4870843 (by decide +kernel))
    (positive 7 3 p4870843 (by decide +kernel))

theorem span2207 {m : ℕ} (lo : 2207 ≤ m) (hi : m < 2213) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2207
  · simpa only [same] using counter2207
  · exact False.elim (no_prime_in_gap (start:=2208) (ds:=[2,47,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2213 : ¬NoShared 2213 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p4897363 (by decide +kernel))
    (positive 7 3 p4897363 (by decide +kernel))

theorem span2213 {m : ℕ} (lo : 2213 ≤ m) (hi : m < 2221) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2213
  · simpa only [same] using counter2213
  · exact False.elim (no_prime_in_gap (start:=2214) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
