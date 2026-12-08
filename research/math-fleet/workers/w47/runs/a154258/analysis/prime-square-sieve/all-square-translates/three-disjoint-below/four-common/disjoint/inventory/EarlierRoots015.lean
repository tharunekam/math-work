import FourSetWitness
import FourProofP014
import FourProofP015

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter1117 : ¬NoShared 1117 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p1247627 (by decide +kernel))
    (positive 2 6 p1247627 (by decide +kernel))

theorem span1117 {m : ℕ} (lo : 1117 ≤ m) (hi : m < 1123) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1117
  · simpa only [same] using counter1117
  · exact False.elim (no_prime_in_gap (start:=1118) (ds:=[2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1123 : ¬NoShared 1123 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p1261121 (by decide +kernel))
    (positive 3 4 p1261121 (by decide +kernel))

theorem span1123 {m : ℕ} (lo : 1123 ≤ m) (hi : m < 1129) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1123
  · simpa only [same] using counter1123
  · exact False.elim (no_prime_in_gap (start:=1124) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1129 : ¬NoShared 1129 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p1274633 (by decide +kernel))
    (positive 3 4 p1274633 (by decide +kernel))

theorem span1129 {m : ℕ} (lo : 1129 ≤ m) (hi : m < 1151) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1129
  · simpa only [same] using counter1129
  · exact False.elim (no_prime_in_gap (start:=1130) (ds:=[2,3,2,11,2,5,2,3,2,17,2,7,2,3,2,5,2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1151 : ¬NoShared 1151 :=
  overlap (k:=1) (l:=3) (by decide +kernel)
    (positive 12 4 p1324651 (by decide +kernel))
    (positive 6 7 p1324651 (by decide +kernel))

theorem span1151 {m : ℕ} (lo : 1151 ≤ m) (hi : m < 1153) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1151
  · simpa only [same] using counter1151
  · exact False.elim (no_prime_in_gap (start:=1152) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1153 : ¬NoShared 1153 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1329407 (by decide +kernel))
    (positive 2 3 p1329407 (by decide +kernel))

theorem span1153 {m : ℕ} (lo : 1153 ≤ m) (hi : m < 1163) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1153
  · simpa only [same] using counter1153
  · exact False.elim (no_prime_in_gap (start:=1154) (ds:=[2,3,2,13,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1163 : ¬NoShared 1163 :=
  overlap (k:=1) (l:=3) (by decide +kernel)
    (positive 12 4 p1352419 (by decide +kernel))
    (positive 6 7 p1352419 (by decide +kernel))

theorem span1163 {m : ℕ} (lo : 1163 ≤ m) (hi : m < 1171) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1163
  · simpa only [same] using counter1163
  · exact False.elim (no_prime_in_gap (start:=1164) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1171 : ¬NoShared 1171 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p1371217 (by decide +kernel))
    (positive 3 5 p1371217 (by decide +kernel))

theorem span1171 {m : ℕ} (lo : 1171 ≤ m) (hi : m < 1181) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1171
  · simpa only [same] using counter1171
  · exact False.elim (no_prime_in_gap (start:=1172) (ds:=[2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1181 : ¬NoShared 1181 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p1394753 (by decide +kernel))
    (positive 3 4 p1394753 (by decide +kernel))

theorem span1181 {m : ℕ} (lo : 1181 ≤ m) (hi : m < 1187) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1181
  · simpa only [same] using counter1181
  · exact False.elim (no_prime_in_gap (start:=1182) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1187 : ¬NoShared 1187 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p1408963 (by decide +kernel))
    (positive 7 3 p1408963 (by decide +kernel))

theorem span1187 {m : ℕ} (lo : 1187 ≤ m) (hi : m < 1193) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1187
  · simpa only [same] using counter1187
  · exact False.elim (no_prime_in_gap (start:=1188) (ds:=[2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1193 : ¬NoShared 1193 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p1423243 (by decide +kernel))
    (positive 7 3 p1423243 (by decide +kernel))

theorem span1193 {m : ℕ} (lo : 1193 ≤ m) (hi : m < 1201) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1193
  · simpa only [same] using counter1193
  · exact False.elim (no_prime_in_gap (start:=1194) (ds:=[2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1201 : ¬NoShared 1201 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p1442393 (by decide +kernel))
    (positive 3 4 p1442393 (by decide +kernel))

theorem span1201 {m : ℕ} (lo : 1201 ≤ m) (hi : m < 1213) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1201
  · simpa only [same] using counter1201
  · exact False.elim (no_prime_in_gap (start:=1202) (ds:=[2,3,2,5,2,17,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1213 : ¬NoShared 1213 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p1471361 (by decide +kernel))
    (positive 3 4 p1471361 (by decide +kernel))

theorem span1213 {m : ℕ} (lo : 1213 ≤ m) (hi : m < 1217) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1213
  · simpa only [same] using counter1213
  · exact False.elim (no_prime_in_gap (start:=1214) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
