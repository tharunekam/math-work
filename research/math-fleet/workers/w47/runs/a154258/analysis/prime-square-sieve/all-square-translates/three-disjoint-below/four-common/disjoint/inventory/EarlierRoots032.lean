import FourSetWitness
import FourProofP018

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter2689 : ¬NoShared 2689 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 6 p7230647 (by decide +kernel))
    (positive 8 6 p7230647 (by decide +kernel))

theorem span2689 {m : ℕ} (lo : 2689 ≤ m) (hi : m < 2693) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2689
  · simpa only [same] using counter2689
  · exact False.elim (no_prime_in_gap (start:=2690) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2693 : ¬NoShared 2693 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p7252187 (by decide +kernel))
    (positive 2 6 p7252187 (by decide +kernel))

theorem span2693 {m : ℕ} (lo : 2693 ≤ m) (hi : m < 2699) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2693
  · simpa only [same] using counter2693
  · exact False.elim (no_prime_in_gap (start:=2694) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2699 : ¬NoShared 2699 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p7284569 (by decide +kernel))
    (positive 9 4 p7284569 (by decide +kernel))

theorem span2699 {m : ℕ} (lo : 2699 ≤ m) (hi : m < 2707) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2699
  · simpa only [same] using counter2699
  · exact False.elim (no_prime_in_gap (start:=2700) (ds:=[2,37,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2707 : ¬NoShared 2707 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p7327847 (by decide +kernel))
    (positive 2 3 p7327847 (by decide +kernel))

theorem span2707 {m : ℕ} (lo : 2707 ≤ m) (hi : m < 2711) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2707
  · simpa only [same] using counter2707
  · exact False.elim (no_prime_in_gap (start:=2708) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2711 : ¬NoShared 2711 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p7349513 (by decide +kernel))
    (positive 3 4 p7349513 (by decide +kernel))

theorem span2711 {m : ℕ} (lo : 2711 ≤ m) (hi : m < 2713) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2711
  · simpa only [same] using counter2711
  · exact False.elim (no_prime_in_gap (start:=2712) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2713 : ¬NoShared 2713 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p7360363 (by decide +kernel))
    (positive 7 3 p7360363 (by decide +kernel))

theorem span2713 {m : ℕ} (lo : 2713 ≤ m) (hi : m < 2719) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2713
  · simpa only [same] using counter2713
  · exact False.elim (no_prime_in_gap (start:=2714) (ds:=[2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2719 : ¬NoShared 2719 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p7392953 (by decide +kernel))
    (positive 3 4 p7392953 (by decide +kernel))

theorem span2719 {m : ℕ} (lo : 2719 ≤ m) (hi : m < 2729) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2719
  · simpa only [same] using counter2719
  · exact False.elim (no_prime_in_gap (start:=2720) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2729 : ¬NoShared 2729 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p7447439 (by decide +kernel))
    (positive 2 3 p7447439 (by decide +kernel))

theorem span2729 {m : ℕ} (lo : 2729 ≤ m) (hi : m < 2731) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2729
  · simpa only [same] using counter2729
  · exact False.elim (no_prime_in_gap (start:=2730) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2731 : ¬NoShared 2731 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 10 4 p7458299 (by decide +kernel))
    (positive 2 6 p7458299 (by decide +kernel))

theorem span2731 {m : ℕ} (lo : 2731 ≤ m) (hi : m < 2741) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2731
  · simpa only [same] using counter2731
  · exact False.elim (no_prime_in_gap (start:=2732) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2741 : ¬NoShared 2741 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p7513073 (by decide +kernel))
    (positive 3 4 p7513073 (by decide +kernel))

theorem span2741 {m : ℕ} (lo : 2741 ≤ m) (hi : m < 2749) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2741
  · simpa only [same] using counter2741
  · exact False.elim (no_prime_in_gap (start:=2742) (ds:=[2,13,2,3,2,41,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2749 : ¬NoShared 2749 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p7556999 (by decide +kernel))
    (positive 2 3 p7556999 (by decide +kernel))

theorem span2749 {m : ℕ} (lo : 2749 ≤ m) (hi : m < 2753) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2749
  · simpa only [same] using counter2749
  · exact False.elim (no_prime_in_gap (start:=2750) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2753 : ¬NoShared 2753 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p7579003 (by decide +kernel))
    (positive 7 3 p7579003 (by decide +kernel))

theorem span2753 {m : ℕ} (lo : 2753 ≤ m) (hi : m < 2767) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2753
  · simpa only [same] using counter2753
  · exact False.elim (no_prime_in_gap (start:=2754) (ds:=[2,5,2,3,2,31,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
