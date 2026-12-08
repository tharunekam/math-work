import FourSetWitness
import FourProofP013
import FourProofP014

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter877 : ¬NoShared 877 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p769123 (by decide +kernel))
    (positive 7 3 p769123 (by decide +kernel))

theorem span877 {m : ℕ} (lo : 877 ≤ m) (hi : m < 881) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 877
  · simpa only [same] using counter877
  · exact False.elim (no_prime_in_gap (start:=878) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter881 : ¬NoShared 881 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p776159 (by decide +kernel))
    (positive 2 3 p776159 (by decide +kernel))

theorem span881 {m : ℕ} (lo : 881 ≤ m) (hi : m < 883) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 881
  · simpa only [same] using counter881
  · exact False.elim (no_prime_in_gap (start:=882) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter883 : ¬NoShared 883 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p779657 (by decide +kernel))
    (positive 9 4 p779657 (by decide +kernel))

theorem span883 {m : ℕ} (lo : 883 ≤ m) (hi : m < 887) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 883
  · simpa only [same] using counter883
  · exact False.elim (no_prime_in_gap (start:=884) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter887 : ¬NoShared 887 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p786763 (by decide +kernel))
    (positive 7 3 p786763 (by decide +kernel))

theorem span887 {m : ℕ} (lo : 887 ≤ m) (hi : m < 907) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 887
  · simpa only [same] using counter887
  · exact False.elim (no_prime_in_gap (start:=888) (ds:=[2,7,2,3,2,19,2,5,2,3,2,29,2,17,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter907 : ¬NoShared 907 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p822587 (by decide +kernel))
    (positive 2 6 p822587 (by decide +kernel))

theorem span907 {m : ℕ} (lo : 907 ≤ m) (hi : m < 911) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 907
  · simpa only [same] using counter907
  · exact False.elim (no_prime_in_gap (start:=908) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter911 : ¬NoShared 911 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p829867 (by decide +kernel))
    (positive 2 6 p829867 (by decide +kernel))

theorem span911 {m : ℕ} (lo : 911 ≤ m) (hi : m < 919) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 911
  · simpa only [same] using counter911
  · exact False.elim (no_prime_in_gap (start:=912) (ds:=[2,11,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter919 : ¬NoShared 919 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p844553 (by decide +kernel))
    (positive 3 4 p844553 (by decide +kernel))

theorem span919 {m : ℕ} (lo : 919 ≤ m) (hi : m < 929) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 919
  · simpa only [same] using counter919
  · exact False.elim (no_prime_in_gap (start:=920) (ds:=[2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter929 : ¬NoShared 929 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p863017 (by decide +kernel))
    (positive 3 5 p863017 (by decide +kernel))

theorem span929 {m : ℕ} (lo : 929 ≤ m) (hi : m < 937) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 929
  · simpa only [same] using counter929
  · exact False.elim (no_prime_in_gap (start:=930) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter937 : ¬NoShared 937 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p877937 (by decide +kernel))
    (positive 9 4 p877937 (by decide +kernel))

theorem span937 {m : ℕ} (lo : 937 ≤ m) (hi : m < 941) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 937
  · simpa only [same] using counter937
  · exact False.elim (no_prime_in_gap (start:=938) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter941 : ¬NoShared 941 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p885473 (by decide +kernel))
    (positive 3 4 p885473 (by decide +kernel))

theorem span941 {m : ℕ} (lo : 941 ≤ m) (hi : m < 947) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 941
  · simpa only [same] using counter941
  · exact False.elim (no_prime_in_gap (start:=942) (ds:=[2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter947 : ¬NoShared 947 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p896803 (by decide +kernel))
    (positive 7 3 p896803 (by decide +kernel))

theorem span947 {m : ℕ} (lo : 947 ≤ m) (hi : m < 953) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 947
  · simpa only [same] using counter947
  · exact False.elim (no_prime_in_gap (start:=948) (ds:=[2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter953 : ¬NoShared 953 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p908153 (by decide +kernel))
    (positive 4 6 p908153 (by decide +kernel))

theorem span953 {m : ℕ} (lo : 953 ≤ m) (hi : m < 967) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 953
  · simpa only [same] using counter953
  · exact False.elim (no_prime_in_gap (start:=954) (ds:=[2,5,2,3,2,7,2,31,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
