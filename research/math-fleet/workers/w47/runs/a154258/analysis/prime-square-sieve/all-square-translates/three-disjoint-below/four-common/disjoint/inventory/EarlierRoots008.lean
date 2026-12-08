import FourSetWitness
import FourProofP011
import FourProofP012

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter563 : ¬NoShared 563 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p316961 (by decide +kernel))
    (positive 3 4 p316961 (by decide +kernel))

theorem span563 {m : ℕ} (lo : 563 ≤ m) (hi : m < 569) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 563
  · simpa only [same] using counter563
  · exact False.elim (no_prime_in_gap (start:=564) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter569 : ¬NoShared 569 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p323759 (by decide +kernel))
    (positive 2 3 p323759 (by decide +kernel))

theorem span569 {m : ℕ} (lo : 569 ≤ m) (hi : m < 571) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 569
  · simpa only [same] using counter569
  · exact False.elim (no_prime_in_gap (start:=570) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter571 : ¬NoShared 571 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p325987 (by decide +kernel))
    (positive 2 6 p325987 (by decide +kernel))

theorem span571 {m : ℕ} (lo : 571 ≤ m) (hi : m < 577) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 571
  · simpa only [same] using counter571
  · exact False.elim (no_prime_in_gap (start:=572) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter577 : ¬NoShared 577 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p332921 (by decide +kernel))
    (positive 3 4 p332921 (by decide +kernel))

theorem span577 {m : ℕ} (lo : 577 ≤ m) (hi : m < 587) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 577
  · simpa only [same] using counter577
  · exact False.elim (no_prime_in_gap (start:=578) (ds:=[2,3,2,7,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter587 : ¬NoShared 587 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p344567 (by decide +kernel))
    (positive 2 3 p344567 (by decide +kernel))

theorem span587 {m : ℕ} (lo : 587 ≤ m) (hi : m < 593) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 587
  · simpa only [same] using counter587
  · exact False.elim (no_prime_in_gap (start:=588) (ds:=[2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter593 : ¬NoShared 593 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p351643 (by decide +kernel))
    (positive 7 3 p351643 (by decide +kernel))

theorem span593 {m : ℕ} (lo : 593 ≤ m) (hi : m < 599) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 593
  · simpa only [same] using counter593
  · exact False.elim (no_prime_in_gap (start:=594) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter599 : ¬NoShared 599 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p358793 (by decide +kernel))
    (positive 3 4 p358793 (by decide +kernel))

theorem span599 {m : ℕ} (lo : 599 ≤ m) (hi : m < 601) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 599
  · simpa only [same] using counter599
  · exact False.elim (no_prime_in_gap (start:=600) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter601 : ¬NoShared 601 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 7 p361033 (by decide +kernel))
    (positive 3 7 p361033 (by decide +kernel))

theorem span601 {m : ℕ} (lo : 601 ≤ m) (hi : m < 607) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 601
  · simpa only [same] using counter601
  · exact False.elim (no_prime_in_gap (start:=602) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter607 : ¬NoShared 607 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p368447 (by decide +kernel))
    (positive 2 3 p368447 (by decide +kernel))

theorem span607 {m : ℕ} (lo : 607 ≤ m) (hi : m < 613) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 607
  · simpa only [same] using counter607
  · exact False.elim (no_prime_in_gap (start:=608) (ds:=[2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter613 : ¬NoShared 613 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p375761 (by decide +kernel))
    (positive 3 4 p375761 (by decide +kernel))

theorem span613 {m : ℕ} (lo : 613 ≤ m) (hi : m < 617) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 613
  · simpa only [same] using counter613
  · exact False.elim (no_prime_in_gap (start:=614) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter617 : ¬NoShared 617 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p380657 (by decide +kernel))
    (positive 9 4 p380657 (by decide +kernel))

theorem span617 {m : ℕ} (lo : 617 ≤ m) (hi : m < 619) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 617
  · simpa only [same] using counter617
  · exact False.elim (no_prime_in_gap (start:=618) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter619 : ¬NoShared 619 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p383153 (by decide +kernel))
    (positive 3 4 p383153 (by decide +kernel))

theorem span619 {m : ℕ} (lo : 619 ≤ m) (hi : m < 631) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 619
  · simpa only [same] using counter619
  · exact False.elim (no_prime_in_gap (start:=620) (ds:=[2,3,2,7,2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
