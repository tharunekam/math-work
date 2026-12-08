import FourSetWitness
import FourProofP012
import FourProofP013

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter709 : ¬NoShared 709 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 11 p494761 (by decide +kernel))
    (positive 3 11 p494761 (by decide +kernel))

theorem span709 {m : ℕ} (lo : 709 ≤ m) (hi : m < 719) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 709
  · simpa only [same] using counter709
  · exact False.elim (no_prime_in_gap (start:=710) (ds:=[2,3,2,23,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter719 : ¬NoShared 719 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p516959 (by decide +kernel))
    (positive 2 3 p516959 (by decide +kernel))

theorem span719 {m : ℕ} (lo : 719 ≤ m) (hi : m < 727) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 719
  · simpa only [same] using counter719
  · exact False.elim (no_prime_in_gap (start:=720) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter727 : ¬NoShared 727 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p528527 (by decide +kernel))
    (positive 2 3 p528527 (by decide +kernel))

theorem span727 {m : ℕ} (lo : 727 ≤ m) (hi : m < 733) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 727
  · simpa only [same] using counter727
  · exact False.elim (no_prime_in_gap (start:=728) (ds:=[2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter733 : ¬NoShared 733 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p537287 (by decide +kernel))
    (positive 2 3 p537287 (by decide +kernel))

theorem span733 {m : ℕ} (lo : 733 ≤ m) (hi : m < 739) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 733
  · simpa only [same] using counter733
  · exact False.elim (no_prime_in_gap (start:=734) (ds:=[2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter739 : ¬NoShared 739 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p546097 (by decide +kernel))
    (positive 3 5 p546097 (by decide +kernel))

theorem span739 {m : ℕ} (lo : 739 ≤ m) (hi : m < 743) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 739
  · simpa only [same] using counter739
  · exact False.elim (no_prime_in_gap (start:=740) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter743 : ¬NoShared 743 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p552047 (by decide +kernel))
    (positive 2 3 p552047 (by decide +kernel))

theorem span743 {m : ℕ} (lo : 743 ≤ m) (hi : m < 751) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 743
  · simpa only [same] using counter743
  · exact False.elim (no_prime_in_gap (start:=744) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter751 : ¬NoShared 751 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p563999 (by decide +kernel))
    (positive 2 3 p563999 (by decide +kernel))

theorem span751 {m : ℕ} (lo : 751 ≤ m) (hi : m < 757) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 751
  · simpa only [same] using counter751
  · exact False.elim (no_prime_in_gap (start:=752) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter757 : ¬NoShared 757 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p573047 (by decide +kernel))
    (positive 2 3 p573047 (by decide +kernel))

theorem span757 {m : ℕ} (lo : 757 ≤ m) (hi : m < 761) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 757
  · simpa only [same] using counter757
  · exact False.elim (no_prime_in_gap (start:=758) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter761 : ¬NoShared 761 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p579119 (by decide +kernel))
    (positive 2 3 p579119 (by decide +kernel))

theorem span761 {m : ℕ} (lo : 761 ≤ m) (hi : m < 769) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 761
  · simpa only [same] using counter761
  · exact False.elim (no_prime_in_gap (start:=762) (ds:=[2,7,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter769 : ¬NoShared 769 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 6 p591287 (by decide +kernel))
    (positive 8 6 p591287 (by decide +kernel))

theorem span769 {m : ℕ} (lo : 769 ≤ m) (hi : m < 773) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 769
  · simpa only [same] using counter769
  · exact False.elim (no_prime_in_gap (start:=770) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter773 : ¬NoShared 773 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p597523 (by decide +kernel))
    (positive 7 3 p597523 (by decide +kernel))

theorem span773 {m : ℕ} (lo : 773 ≤ m) (hi : m < 787) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 773
  · simpa only [same] using counter773
  · exact False.elim (no_prime_in_gap (start:=774) (ds:=[2,5,2,3,2,19,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter787 : ¬NoShared 787 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p619363 (by decide +kernel))
    (positive 7 3 p619363 (by decide +kernel))

theorem span787 {m : ℕ} (lo : 787 ≤ m) (hi : m < 797) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 787
  · simpa only [same] using counter787
  · exact False.elim (no_prime_in_gap (start:=788) (ds:=[2,3,2,7,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
