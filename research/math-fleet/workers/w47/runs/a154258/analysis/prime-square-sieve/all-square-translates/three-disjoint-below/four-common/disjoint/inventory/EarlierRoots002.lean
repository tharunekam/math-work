import FourSetWitness
import FourProofP006
import FourProofP007
import FourProofP008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter127 : ¬NoShared 127 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p16127 (by decide +kernel))
    (positive 2 3 p16127 (by decide +kernel))

theorem span127 {m : ℕ} (lo : 127 ≤ m) (hi : m < 131) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 127
  · simpa only [same] using counter127
  · exact False.elim (no_prime_in_gap (start:=128) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter131 : ¬NoShared 131 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p17159 (by decide +kernel))
    (positive 2 3 p17159 (by decide +kernel))

theorem span131 {m : ℕ} (lo : 131 ≤ m) (hi : m < 137) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 131
  · simpa only [same] using counter131
  · exact False.elim (no_prime_in_gap (start:=132) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter137 : ¬NoShared 137 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p18713 (by decide +kernel))
    (positive 4 6 p18713 (by decide +kernel))

theorem span137 {m : ℕ} (lo : 137 ≤ m) (hi : m < 139) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 137
  · simpa only [same] using counter137
  · exact False.elim (no_prime_in_gap (start:=138) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter139 : ¬NoShared 139 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p19319 (by decide +kernel))
    (positive 2 3 p19319 (by decide +kernel))

theorem span139 {m : ℕ} (lo : 139 ≤ m) (hi : m < 149) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 139
  · simpa only [same] using counter139
  · exact False.elim (no_prime_in_gap (start:=140) (ds:=[2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter149 : ¬NoShared 149 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p22193 (by decide +kernel))
    (positive 3 4 p22193 (by decide +kernel))

theorem span149 {m : ℕ} (lo : 149 ≤ m) (hi : m < 151) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 149
  · simpa only [same] using counter149
  · exact False.elim (no_prime_in_gap (start:=150) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter151 : ¬NoShared 151 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p22787 (by decide +kernel))
    (positive 8 3 p22787 (by decide +kernel))

theorem span151 {m : ℕ} (lo : 151 ≤ m) (hi : m < 157) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 151
  · simpa only [same] using counter151
  · exact False.elim (no_prime_in_gap (start:=152) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter157 : ¬NoShared 157 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p24593 (by decide +kernel))
    (positive 4 6 p24593 (by decide +kernel))

theorem span157 {m : ℕ} (lo : 157 ≤ m) (hi : m < 163) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 157
  · simpa only [same] using counter157
  · exact False.elim (no_prime_in_gap (start:=158) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter163 : ¬NoShared 163 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p26561 (by decide +kernel))
    (positive 3 4 p26561 (by decide +kernel))

theorem span163 {m : ℕ} (lo : 163 ≤ m) (hi : m < 167) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 163
  · simpa only [same] using counter163
  · exact False.elim (no_prime_in_gap (start:=164) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter167 : ¬NoShared 167 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p27883 (by decide +kernel))
    (positive 7 3 p27883 (by decide +kernel))

theorem span167 {m : ℕ} (lo : 167 ≤ m) (hi : m < 173) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 167
  · simpa only [same] using counter167
  · exact False.elim (no_prime_in_gap (start:=168) (ds:=[2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter173 : ¬NoShared 173 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p29927 (by decide +kernel))
    (positive 2 3 p29927 (by decide +kernel))

theorem span173 {m : ℕ} (lo : 173 ≤ m) (hi : m < 179) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 173
  · simpa only [same] using counter173
  · exact False.elim (no_prime_in_gap (start:=174) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter179 : ¬NoShared 179 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p32027 (by decide +kernel))
    (positive 8 3 p32027 (by decide +kernel))

theorem span179 {m : ℕ} (lo : 179 ≤ m) (hi : m < 181) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 179
  · simpa only [same] using counter179
  · exact False.elim (no_prime_in_gap (start:=180) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter181 : ¬NoShared 181 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p32707 (by decide +kernel))
    (positive 2 6 p32707 (by decide +kernel))

theorem span181 {m : ℕ} (lo : 181 ≤ m) (hi : m < 191) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 181
  · simpa only [same] using counter181
  · exact False.elim (no_prime_in_gap (start:=182) (ds:=[2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
