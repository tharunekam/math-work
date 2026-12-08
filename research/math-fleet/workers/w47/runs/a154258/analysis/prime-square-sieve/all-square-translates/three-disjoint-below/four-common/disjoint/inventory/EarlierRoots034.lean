import FourSetWitness
import FourProofP018
import FourProofP019

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter2857 : ¬NoShared 2857 :=
  overlap (k:=1) (l:=3) (by decide +kernel)
    (positive 12 4 p8162299 (by decide +kernel))
    (positive 6 7 p8162299 (by decide +kernel))

theorem span2857 {m : ℕ} (lo : 2857 ≤ m) (hi : m < 2861) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2857
  · simpa only [same] using counter2857
  · exact False.elim (no_prime_in_gap (start:=2858) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2861 : ¬NoShared 2861 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p8185259 (by decide +kernel))
    (positive 2 6 p8185259 (by decide +kernel))

theorem span2861 {m : ℕ} (lo : 2861 ≤ m) (hi : m < 2879) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2861
  · simpa only [same] using counter2861
  · exact False.elim (no_prime_in_gap (start:=2862) (ds:=[2,7,2,3,2,47,2,19,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2879 : ¬NoShared 2879 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p8288633 (by decide +kernel))
    (positive 3 4 p8288633 (by decide +kernel))

theorem span2879 {m : ℕ} (lo : 2879 ≤ m) (hi : m < 2887) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2879
  · simpa only [same] using counter2879
  · exact False.elim (no_prime_in_gap (start:=2880) (ds:=[2,43,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2887 : ¬NoShared 2887 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p8334713 (by decide +kernel))
    (positive 4 6 p8334713 (by decide +kernel))

theorem span2887 {m : ℕ} (lo : 2887 ≤ m) (hi : m < 2897) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2887
  · simpa only [same] using counter2887
  · exact False.elim (no_prime_in_gap (start:=2888) (ds:=[2,3,2,7,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2897 : ¬NoShared 2897 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p8392607 (by decide +kernel))
    (positive 2 3 p8392607 (by decide +kernel))

theorem span2897 {m : ℕ} (lo : 2897 ≤ m) (hi : m < 2903) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2897
  · simpa only [same] using counter2897
  · exact False.elim (no_prime_in_gap (start:=2898) (ds:=[2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2903 : ¬NoShared 2903 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p8427403 (by decide +kernel))
    (positive 7 3 p8427403 (by decide +kernel))

theorem span2903 {m : ℕ} (lo : 2903 ≤ m) (hi : m < 2909) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2903
  · simpa only [same] using counter2903
  · exact False.elim (no_prime_in_gap (start:=2904) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2909 : ¬NoShared 2909 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p8462249 (by decide +kernel))
    (positive 9 4 p8462249 (by decide +kernel))

theorem span2909 {m : ℕ} (lo : 2909 ≤ m) (hi : m < 2917) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2909
  · simpa only [same] using counter2909
  · exact False.elim (no_prime_in_gap (start:=2910) (ds:=[2,41,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2917 : ¬NoShared 2917 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p8508881 (by decide +kernel))
    (positive 3 4 p8508881 (by decide +kernel))

theorem span2917 {m : ℕ} (lo : 2917 ≤ m) (hi : m < 2927) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2917
  · simpa only [same] using counter2917
  · exact False.elim (no_prime_in_gap (start:=2918) (ds:=[2,3,2,23,2,37,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2927 : ¬NoShared 2927 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p8567297 (by decide +kernel))
    (positive 9 4 p8567297 (by decide +kernel))

theorem span2927 {m : ℕ} (lo : 2927 ≤ m) (hi : m < 2939) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2927
  · simpa only [same] using counter2927
  · exact False.elim (no_prime_in_gap (start:=2928) (ds:=[2,29,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2939 : ¬NoShared 2939 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p8637697 (by decide +kernel))
    (positive 3 5 p8637697 (by decide +kernel))

theorem span2939 {m : ℕ} (lo : 2939 ≤ m) (hi : m < 2953) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2939
  · simpa only [same] using counter2939
  · exact False.elim (no_prime_in_gap (start:=2940) (ds:=[2,17,2,3,2,5,2,7,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2953 : ¬NoShared 2953 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p8720177 (by decide +kernel))
    (positive 9 4 p8720177 (by decide +kernel))

theorem span2953 {m : ℕ} (lo : 2953 ≤ m) (hi : m < 2957) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2953
  · simpa only [same] using counter2953
  · exact False.elim (no_prime_in_gap (start:=2954) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2957 : ¬NoShared 2957 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p8743843 (by decide +kernel))
    (positive 7 3 p8743843 (by decide +kernel))

theorem span2957 {m : ℕ} (lo : 2957 ≤ m) (hi : m < 2963) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2957
  · simpa only [same] using counter2957
  · exact False.elim (no_prime_in_gap (start:=2958) (ds:=[2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
