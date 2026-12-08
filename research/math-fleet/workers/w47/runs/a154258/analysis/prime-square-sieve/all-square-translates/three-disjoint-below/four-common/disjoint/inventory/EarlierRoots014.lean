import FourSetWitness
import FourProofP014

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter1039 : ¬NoShared 1039 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 8 p1079081 (by decide +kernel))
    (positive 3 8 p1079081 (by decide +kernel))

theorem span1039 {m : ℕ} (lo : 1039 ≤ m) (hi : m < 1049) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1039
  · simpa only [same] using counter1039
  · exact False.elim (no_prime_in_gap (start:=1040) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1049 : ¬NoShared 1049 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p1100387 (by decide +kernel))
    (positive 8 3 p1100387 (by decide +kernel))

theorem span1049 {m : ℕ} (lo : 1049 ≤ m) (hi : m < 1051) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1049
  · simpa only [same] using counter1049
  · exact False.elim (no_prime_in_gap (start:=1050) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1051 : ¬NoShared 1051 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1104599 (by decide +kernel))
    (positive 2 3 p1104599 (by decide +kernel))

theorem span1051 {m : ℕ} (lo : 1051 ≤ m) (hi : m < 1061) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1051
  · simpa only [same] using counter1051
  · exact False.elim (no_prime_in_gap (start:=1052) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1061 : ¬NoShared 1061 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p1125713 (by decide +kernel))
    (positive 3 4 p1125713 (by decide +kernel))

theorem span1061 {m : ℕ} (lo : 1061 ≤ m) (hi : m < 1063) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1061
  · simpa only [same] using counter1061
  · exact False.elim (no_prime_in_gap (start:=1062) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1063 : ¬NoShared 1063 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p1129963 (by decide +kernel))
    (positive 7 3 p1129963 (by decide +kernel))

theorem span1063 {m : ℕ} (lo : 1063 ≤ m) (hi : m < 1069) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1063
  · simpa only [same] using counter1063
  · exact False.elim (no_prime_in_gap (start:=1064) (ds:=[2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1069 : ¬NoShared 1069 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1142759 (by decide +kernel))
    (positive 2 3 p1142759 (by decide +kernel))

theorem span1069 {m : ℕ} (lo : 1069 ≤ m) (hi : m < 1087) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1069
  · simpa only [same] using counter1069
  · exact False.elim (no_prime_in_gap (start:=1070) (ds:=[2,3,2,29,2,5,2,3,2,13,2,23,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1087 : ¬NoShared 1087 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p1181563 (by decide +kernel))
    (positive 7 3 p1181563 (by decide +kernel))

theorem span1087 {m : ℕ} (lo : 1087 ≤ m) (hi : m < 1091) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1087
  · simpa only [same] using counter1087
  · exact False.elim (no_prime_in_gap (start:=1088) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1091 : ¬NoShared 1091 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p1190279 (by decide +kernel))
    (positive 2 3 p1190279 (by decide +kernel))

theorem span1091 {m : ℕ} (lo : 1091 ≤ m) (hi : m < 1093) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1091
  · simpa only [same] using counter1091
  · exact False.elim (no_prime_in_gap (start:=1092) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1093 : ¬NoShared 1093 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p1194593 (by decide +kernel))
    (positive 4 6 p1194593 (by decide +kernel))

theorem span1093 {m : ℕ} (lo : 1093 ≤ m) (hi : m < 1097) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1093
  · simpa only [same] using counter1093
  · exact False.elim (no_prime_in_gap (start:=1094) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1097 : ¬NoShared 1097 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 5 6 p1203343 (by decide +kernel))
    (positive 7 6 p1203343 (by decide +kernel))

theorem span1097 {m : ℕ} (lo : 1097 ≤ m) (hi : m < 1103) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1097
  · simpa only [same] using counter1097
  · exact False.elim (no_prime_in_gap (start:=1098) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1103 : ¬NoShared 1103 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p1216603 (by decide +kernel))
    (positive 7 3 p1216603 (by decide +kernel))

theorem span1103 {m : ℕ} (lo : 1103 ≤ m) (hi : m < 1109) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1103
  · simpa only [same] using counter1103
  · exact False.elim (no_prime_in_gap (start:=1104) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter1109 : ¬NoShared 1109 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p1229873 (by decide +kernel))
    (positive 3 4 p1229873 (by decide +kernel))

theorem span1109 {m : ℕ} (lo : 1109 ≤ m) (hi : m < 1117) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 1109
  · simpa only [same] using counter1109
  · exact False.elim (no_prime_in_gap (start:=1110) (ds:=[2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
