import FourSetWitness
import FourProofP018

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter2609 : ¬NoShared 2609 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 16 7 p6805727 (by decide +kernel))
    (positive 2 9 p6805727 (by decide +kernel))

theorem span2609 {m : ℕ} (lo : 2609 ≤ m) (hi : m < 2617) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2609
  · simpa only [same] using counter2609
  · exact False.elim (no_prime_in_gap (start:=2610) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2617 : ¬NoShared 2617 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p6848657 (by decide +kernel))
    (positive 9 4 p6848657 (by decide +kernel))

theorem span2617 {m : ℕ} (lo : 2617 ≤ m) (hi : m < 2621) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2617
  · simpa only [same] using counter2617
  · exact False.elim (no_prime_in_gap (start:=2618) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2621 : ¬NoShared 2621 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p6869633 (by decide +kernel))
    (positive 3 4 p6869633 (by decide +kernel))

theorem span2621 {m : ℕ} (lo : 2621 ≤ m) (hi : m < 2633) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2621
  · simpa only [same] using counter2621
  · exact False.elim (no_prime_in_gap (start:=2622) (ds:=[2,43,2,3,2,37,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2633 : ¬NoShared 2633 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 10 3 p6932633 (by decide +kernel))
    (positive 4 6 p6932633 (by decide +kernel))

theorem span2633 {m : ℕ} (lo : 2633 ≤ m) (hi : m < 2647) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2633
  · simpa only [same] using counter2633
  · exact False.elim (no_prime_in_gap (start:=2634) (ds:=[2,5,2,3,2,7,2,19,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2647 : ¬NoShared 2647 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p7006607 (by decide +kernel))
    (positive 2 3 p7006607 (by decide +kernel))

theorem span2647 {m : ℕ} (lo : 2647 ≤ m) (hi : m < 2657) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2647
  · simpa only [same] using counter2647
  · exact False.elim (no_prime_in_gap (start:=2648) (ds:=[2,3,2,11,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2657 : ¬NoShared 2657 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p7059617 (by decide +kernel))
    (positive 9 4 p7059617 (by decide +kernel))

theorem span2657 {m : ℕ} (lo : 2657 ≤ m) (hi : m < 2659) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2657
  · simpa only [same] using counter2657
  · exact False.elim (no_prime_in_gap (start:=2658) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2659 : ¬NoShared 2659 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p7070267 (by decide +kernel))
    (positive 8 3 p7070267 (by decide +kernel))

theorem span2659 {m : ℕ} (lo : 2659 ≤ m) (hi : m < 2663) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2659
  · simpa only [same] using counter2659
  · exact False.elim (no_prime_in_gap (start:=2660) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2663 : ¬NoShared 2663 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p7091537 (by decide +kernel))
    (positive 9 4 p7091537 (by decide +kernel))

theorem span2663 {m : ℕ} (lo : 2663 ≤ m) (hi : m < 2671) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2663
  · simpa only [same] using counter2663
  · exact False.elim (no_prime_in_gap (start:=2664) (ds:=[2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2671 : ¬NoShared 2671 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p7134233 (by decide +kernel))
    (positive 3 4 p7134233 (by decide +kernel))

theorem span2671 {m : ℕ} (lo : 2671 ≤ m) (hi : m < 2677) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2671
  · simpa only [same] using counter2671
  · exact False.elim (no_prime_in_gap (start:=2672) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2677 : ¬NoShared 2677 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p7166321 (by decide +kernel))
    (positive 3 4 p7166321 (by decide +kernel))

theorem span2677 {m : ℕ} (lo : 2677 ≤ m) (hi : m < 2683) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2677
  · simpa only [same] using counter2677
  · exact False.elim (no_prime_in_gap (start:=2678) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2683 : ¬NoShared 2683 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p7198483 (by decide +kernel))
    (positive 7 3 p7198483 (by decide +kernel))

theorem span2683 {m : ℕ} (lo : 2683 ≤ m) (hi : m < 2687) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2683
  · simpa only [same] using counter2683
  · exact False.elim (no_prime_in_gap (start:=2684) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter2687 : ¬NoShared 2687 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p7219963 (by decide +kernel))
    (positive 7 3 p7219963 (by decide +kernel))

theorem span2687 {m : ℕ} (lo : 2687 ≤ m) (hi : m < 2689) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 2687
  · simpa only [same] using counter2687
  · exact False.elim (no_prime_in_gap (start:=2688) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
