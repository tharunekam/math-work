import FourSetWitness
import FourProofP008
import FourProofP009

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter191 : ¬NoShared 191 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p36479 (by decide +kernel))
    (positive 2 3 p36479 (by decide +kernel))

theorem span191 {m : ℕ} (lo : 191 ≤ m) (hi : m < 193) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 191
  · simpa only [same] using counter191
  · exact False.elim (no_prime_in_gap (start:=192) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter193 : ¬NoShared 193 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p37243 (by decide +kernel))
    (positive 7 3 p37243 (by decide +kernel))

theorem span193 {m : ℕ} (lo : 193 ≤ m) (hi : m < 197) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 193
  · simpa only [same] using counter193
  · exact False.elim (no_prime_in_gap (start:=194) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter197 : ¬NoShared 197 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p38803 (by decide +kernel))
    (positive 7 3 p38803 (by decide +kernel))

theorem span197 {m : ℕ} (lo : 197 ≤ m) (hi : m < 199) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 197
  · simpa only [same] using counter197
  · exact False.elim (no_prime_in_gap (start:=198) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter199 : ¬NoShared 199 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p39569 (by decide +kernel))
    (positive 9 4 p39569 (by decide +kernel))

theorem span199 {m : ℕ} (lo : 199 ≤ m) (hi : m < 211) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 199
  · simpa only [same] using counter199
  · exact False.elim (no_prime_in_gap (start:=200) (ds:=[2,3,2,7,2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter211 : ¬NoShared 211 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p44519 (by decide +kernel))
    (positive 2 3 p44519 (by decide +kernel))

theorem span211 {m : ℕ} (lo : 211 ≤ m) (hi : m < 223) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 211
  · simpa only [same] using counter211
  · exact False.elim (no_prime_in_gap (start:=212) (ds:=[2,3,2,5,2,7,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter223 : ¬NoShared 223 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p49727 (by decide +kernel))
    (positive 2 3 p49727 (by decide +kernel))

theorem span223 {m : ℕ} (lo : 223 ≤ m) (hi : m < 227) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 223
  · simpa only [same] using counter223
  · exact False.elim (no_prime_in_gap (start:=224) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter227 : ¬NoShared 227 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p51521 (by decide +kernel))
    (positive 3 4 p51521 (by decide +kernel))

theorem span227 {m : ℕ} (lo : 227 ≤ m) (hi : m < 229) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 227
  · simpa only [same] using counter227
  · exact False.elim (no_prime_in_gap (start:=228) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter229 : ¬NoShared 229 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p52433 (by decide +kernel))
    (positive 3 4 p52433 (by decide +kernel))

theorem span229 {m : ℕ} (lo : 229 ≤ m) (hi : m < 233) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 229
  · simpa only [same] using counter229
  · exact False.elim (no_prime_in_gap (start:=230) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter233 : ¬NoShared 233 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p54287 (by decide +kernel))
    (positive 2 3 p54287 (by decide +kernel))

theorem span233 {m : ℕ} (lo : 233 ≤ m) (hi : m < 239) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 233
  · simpa only [same] using counter233
  · exact False.elim (no_prime_in_gap (start:=234) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter239 : ¬NoShared 239 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p57119 (by decide +kernel))
    (positive 2 3 p57119 (by decide +kernel))

theorem span239 {m : ℕ} (lo : 239 ≤ m) (hi : m < 241) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 239
  · simpa only [same] using counter239
  · exact False.elim (no_prime_in_gap (start:=240) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter241 : ¬NoShared 241 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p58073 (by decide +kernel))
    (positive 3 4 p58073 (by decide +kernel))

theorem span241 {m : ℕ} (lo : 241 ≤ m) (hi : m < 251) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 241
  · simpa only [same] using counter241
  · exact False.elim (no_prime_in_gap (start:=242) (ds:=[2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter251 : ¬NoShared 251 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p62987 (by decide +kernel))
    (positive 8 3 p62987 (by decide +kernel))

theorem span251 {m : ℕ} (lo : 251 ≤ m) (hi : m < 257) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 251
  · simpa only [same] using counter251
  · exact False.elim (no_prime_in_gap (start:=252) (ds:=[2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
