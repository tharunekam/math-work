import FourSetWitness
import FourProofP018

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter2767 : ¬NoShared 2767 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p7656281 (by decide +kernel))
    (positive 3 4 p7656281 (by decide +kernel))

theorem span2767 {m : ℕ} (lo : 2767 ≤ m) (hi : m < 2777) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2767
  · simpa only [same] using counter2767
  · exact False.elim (no_prime_in_gap (start:=2768) (ds:=[2,3,2,17,2,47,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2777 : ¬NoShared 2777 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p7711723 (by decide +kernel))
    (positive 7 3 p7711723 (by decide +kernel))

theorem span2777 {m : ℕ} (lo : 2777 ≤ m) (hi : m < 2789) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2777
  · simpa only [same] using counter2777
  · exact False.elim (no_prime_in_gap (start:=2778) (ds:=[2,7,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2789 : ¬NoShared 2789 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 6 p7778447 (by decide +kernel))
    (positive 8 6 p7778447 (by decide +kernel))

theorem span2789 {m : ℕ} (lo : 2789 ≤ m) (hi : m < 2791) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2789
  · simpa only [same] using counter2789
  · exact False.elim (no_prime_in_gap (start:=2790) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2791 : ¬NoShared 2791 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p7789657 (by decide +kernel))
    (positive 3 5 p7789657 (by decide +kernel))

theorem span2791 {m : ℕ} (lo : 2791 ≤ m) (hi : m < 2797) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2791
  · simpa only [same] using counter2791
  · exact False.elim (no_prime_in_gap (start:=2792) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2797 : ¬NoShared 2797 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p7823203 (by decide +kernel))
    (positive 7 3 p7823203 (by decide +kernel))

theorem span2797 {m : ℕ} (lo : 2797 ≤ m) (hi : m < 2801) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2797
  · simpa only [same] using counter2797
  · exact False.elim (no_prime_in_gap (start:=2798) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2801 : ¬NoShared 2801 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p7845587 (by decide +kernel))
    (positive 8 3 p7845587 (by decide +kernel))

theorem span2801 {m : ℕ} (lo : 2801 ≤ m) (hi : m < 2803) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2801
  · simpa only [same] using counter2801
  · exact False.elim (no_prime_in_gap (start:=2802) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2803 : ¬NoShared 2803 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p7856803 (by decide +kernel))
    (positive 7 3 p7856803 (by decide +kernel))

theorem span2803 {m : ℕ} (lo : 2803 ≤ m) (hi : m < 2819) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2803
  · simpa only [same] using counter2803
  · exact False.elim (no_prime_in_gap (start:=2804) (ds:=[2,3,2,7,2,53,2,3,2,29,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2819 : ¬NoShared 2819 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p7946747 (by decide +kernel))
    (positive 8 3 p7946747 (by decide +kernel))

theorem span2819 {m : ℕ} (lo : 2819 ≤ m) (hi : m < 2833) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2819
  · simpa only [same] using counter2819
  · exact False.elim (no_prime_in_gap (start:=2820) (ds:=[2,7,2,3,2,5,2,11,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2833 : ¬NoShared 2833 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p8025883 (by decide +kernel))
    (positive 7 3 p8025883 (by decide +kernel))

theorem span2833 {m : ℕ} (lo : 2833 ≤ m) (hi : m < 2837) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2833
  · simpa only [same] using counter2833
  · exact False.elim (no_prime_in_gap (start:=2834) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2837 : ¬NoShared 2837 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p8048567 (by decide +kernel))
    (positive 2 3 p8048567 (by decide +kernel))

theorem span2837 {m : ℕ} (lo : 2837 ≤ m) (hi : m < 2843) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2837
  · simpa only [same] using counter2837
  · exact False.elim (no_prime_in_gap (start:=2838) (ds:=[2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2843 : ¬NoShared 2843 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 14 6 p8082211 (by decide +kernel))
    (positive 6 8 p8082211 (by decide +kernel))

theorem span2843 {m : ℕ} (lo : 2843 ≤ m) (hi : m < 2851) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2843
  · simpa only [same] using counter2843
  · exact False.elim (no_prime_in_gap (start:=2844) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2851 : ¬NoShared 2851 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p8128187 (by decide +kernel))
    (positive 8 3 p8128187 (by decide +kernel))

theorem span2851 {m : ℕ} (lo : 2851 ≤ m) (hi : m < 2857) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2851
  · simpa only [same] using counter2851
  · exact False.elim (no_prime_in_gap (start:=2852) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
