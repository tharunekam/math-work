import FourSetWitness
import FourProofP015

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter1217 : ¬NoShared 1217 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p1481033 (by decide +kernel))
    (positive 4 6 p1481033 (by decide +kernel))

theorem span1217 {m : ℕ} (lo : 1217 ≤ m) (hi : m < 1223) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1217
  · simpa only [same] using counter1217
  · exact False.elim (no_prime_in_gap (start:=1218) (ds:=[2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1223 : ¬NoShared 1223 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1495727 (by decide +kernel))
    (positive 2 3 p1495727 (by decide +kernel))

theorem span1223 {m : ℕ} (lo : 1223 ≤ m) (hi : m < 1229) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1223
  · simpa only [same] using counter1223
  · exact False.elim (no_prime_in_gap (start:=1224) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1229 : ¬NoShared 1229 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p1510427 (by decide +kernel))
    (positive 8 3 p1510427 (by decide +kernel))

theorem span1229 {m : ℕ} (lo : 1229 ≤ m) (hi : m < 1231) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1229
  · simpa only [same] using counter1229
  · exact False.elim (no_prime_in_gap (start:=1230) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1231 : ¬NoShared 1231 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1515359 (by decide +kernel))
    (positive 2 3 p1515359 (by decide +kernel))

theorem span1231 {m : ℕ} (lo : 1231 ≤ m) (hi : m < 1237) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1231
  · simpa only [same] using counter1231
  · exact False.elim (no_prime_in_gap (start:=1232) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1237 : ¬NoShared 1237 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p1530107 (by decide +kernel))
    (positive 2 6 p1530107 (by decide +kernel))

theorem span1237 {m : ℕ} (lo : 1237 ≤ m) (hi : m < 1249) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1237
  · simpa only [same] using counter1237
  · exact False.elim (no_prime_in_gap (start:=1238) (ds:=[2,3,2,17,2,11,2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1249 : ¬NoShared 1249 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p1559969 (by decide +kernel))
    (positive 9 4 p1559969 (by decide +kernel))

theorem span1249 {m : ℕ} (lo : 1249 ≤ m) (hi : m < 1259) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1249
  · simpa only [same] using counter1249
  · exact False.elim (no_prime_in_gap (start:=1250) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1259 : ¬NoShared 1259 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p1585027 (by decide +kernel))
    (positive 2 6 p1585027 (by decide +kernel))

theorem span1259 {m : ℕ} (lo : 1259 ≤ m) (hi : m < 1277) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1259
  · simpa only [same] using counter1259
  · exact False.elim (no_prime_in_gap (start:=1260) (ds:=[2,13,2,3,2,5,2,7,2,3,2,31,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1277 : ¬NoShared 1277 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p1630721 (by decide +kernel))
    (positive 3 4 p1630721 (by decide +kernel))

theorem span1277 {m : ℕ} (lo : 1277 ≤ m) (hi : m < 1279) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1277
  · simpa only [same] using counter1277
  · exact False.elim (no_prime_in_gap (start:=1278) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1279 : ¬NoShared 1279 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p1635827 (by decide +kernel))
    (positive 8 3 p1635827 (by decide +kernel))

theorem span1279 {m : ℕ} (lo : 1279 ≤ m) (hi : m < 1283) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1279
  · simpa only [same] using counter1279
  · exact False.elim (no_prime_in_gap (start:=1280) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1283 : ¬NoShared 1283 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p1646033 (by decide +kernel))
    (positive 4 6 p1646033 (by decide +kernel))

theorem span1283 {m : ℕ} (lo : 1283 ≤ m) (hi : m < 1289) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1283
  · simpa only [same] using counter1283
  · exact False.elim (no_prime_in_gap (start:=1284) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1289 : ¬NoShared 1289 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1661519 (by decide +kernel))
    (positive 2 3 p1661519 (by decide +kernel))

theorem span1289 {m : ℕ} (lo : 1289 ≤ m) (hi : m < 1291) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1289
  · simpa only [same] using counter1289
  · exact False.elim (no_prime_in_gap (start:=1290) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1291 : ¬NoShared 1291 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p1666657 (by decide +kernel))
    (positive 3 5 p1666657 (by decide +kernel))

theorem span1291 {m : ℕ} (lo : 1291 ≤ m) (hi : m < 1297) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1291
  · simpa only [same] using counter1291
  · exact False.elim (no_prime_in_gap (start:=1292) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
