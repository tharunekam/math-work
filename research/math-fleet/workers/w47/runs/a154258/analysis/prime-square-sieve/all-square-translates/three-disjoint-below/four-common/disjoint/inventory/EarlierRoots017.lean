import FourSetWitness
import FourProofP015

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter1297 : ¬NoShared 1297 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1682207 (by decide +kernel))
    (positive 2 3 p1682207 (by decide +kernel))

theorem span1297 {m : ℕ} (lo : 1297 ≤ m) (hi : m < 1301) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1297
  · simpa only [same] using counter1297
  · exact False.elim (no_prime_in_gap (start:=1298) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1301 : ¬NoShared 1301 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 7 p1692433 (by decide +kernel))
    (positive 3 7 p1692433 (by decide +kernel))

theorem span1301 {m : ℕ} (lo : 1301 ≤ m) (hi : m < 1303) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1301
  · simpa only [same] using counter1301
  · exact False.elim (no_prime_in_gap (start:=1302) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1303 : ¬NoShared 1303 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p1697803 (by decide +kernel))
    (positive 7 3 p1697803 (by decide +kernel))

theorem span1303 {m : ℕ} (lo : 1303 ≤ m) (hi : m < 1307) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1303
  · simpa only [same] using counter1303
  · exact False.elim (no_prime_in_gap (start:=1304) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1307 : ¬NoShared 1307 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1708247 (by decide +kernel))
    (positive 2 3 p1708247 (by decide +kernel))

theorem span1307 {m : ℕ} (lo : 1307 ≤ m) (hi : m < 1319) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1307
  · simpa only [same] using counter1307
  · exact False.elim (no_prime_in_gap (start:=1308) (ds:=[2,7,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1319 : ¬NoShared 1319 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p1739747 (by decide +kernel))
    (positive 8 3 p1739747 (by decide +kernel))

theorem span1319 {m : ℕ} (lo : 1319 ≤ m) (hi : m < 1321) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1319
  · simpa only [same] using counter1319
  · exact False.elim (no_prime_in_gap (start:=1320) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1321 : ¬NoShared 1321 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1745039 (by decide +kernel))
    (positive 2 3 p1745039 (by decide +kernel))

theorem span1321 {m : ℕ} (lo : 1321 ≤ m) (hi : m < 1327) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1321
  · simpa only [same] using counter1321
  · exact False.elim (no_prime_in_gap (start:=1322) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1327 : ¬NoShared 1327 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p1760923 (by decide +kernel))
    (positive 7 3 p1760923 (by decide +kernel))

theorem span1327 {m : ℕ} (lo : 1327 ≤ m) (hi : m < 1361) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1327
  · simpa only [same] using counter1327
  · exact False.elim (no_prime_in_gap (start:=1328) (ds:=[2,3,2,11,2,31,2,3,2,7,2,13,2,3,2,17,2,5,2,3,2,19,2,7,2,3,2,5,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1361 : ¬NoShared 1361 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p1852307 (by decide +kernel))
    (positive 8 3 p1852307 (by decide +kernel))

theorem span1361 {m : ℕ} (lo : 1361 ≤ m) (hi : m < 1367) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1361
  · simpa only [same] using counter1361
  · exact False.elim (no_prime_in_gap (start:=1362) (ds:=[2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1367 : ¬NoShared 1367 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1868687 (by decide +kernel))
    (positive 2 3 p1868687 (by decide +kernel))

theorem span1367 {m : ℕ} (lo : 1367 ≤ m) (hi : m < 1373) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1367
  · simpa only [same] using counter1367
  · exact False.elim (no_prime_in_gap (start:=1368) (ds:=[2,37,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1373 : ¬NoShared 1373 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 5 9 p1883971 (by decide +kernel))
    (positive 7 9 p1883971 (by decide +kernel))

theorem span1373 {m : ℕ} (lo : 1373 ≤ m) (hi : m < 1381) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1373
  · simpa only [same] using counter1373
  · exact False.elim (no_prime_in_gap (start:=1374) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1381 : ¬NoShared 1381 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p1907153 (by decide +kernel))
    (positive 3 4 p1907153 (by decide +kernel))

theorem span1381 {m : ℕ} (lo : 1381 ≤ m) (hi : m < 1399) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1381
  · simpa only [same] using counter1381
  · exact False.elim (no_prime_in_gap (start:=1382) (ds:=[2,3,2,5,2,19,2,3,2,13,2,7,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1399 : ¬NoShared 1399 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p1957187 (by decide +kernel))
    (positive 8 3 p1957187 (by decide +kernel))

theorem span1399 {m : ℕ} (lo : 1399 ≤ m) (hi : m < 1409) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1399
  · simpa only [same] using counter1399
  · exact False.elim (no_prime_in_gap (start:=1400) (ds:=[2,3,2,23,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
