import FourSetWitness
import FourProofP012

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter631 : ¬NoShared 631 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p398129 (by decide +kernel))
    (positive 9 4 p398129 (by decide +kernel))

theorem span631 {m : ℕ} (lo : 631 ≤ m) (hi : m < 641) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 631
  · simpa only [same] using counter631
  · exact False.elim (no_prime_in_gap (start:=632) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter641 : ¬NoShared 641 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p410857 (by decide +kernel))
    (positive 3 5 p410857 (by decide +kernel))

theorem span641 {m : ℕ} (lo : 641 ≤ m) (hi : m < 643) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 641
  · simpa only [same] using counter641
  · exact False.elim (no_prime_in_gap (start:=642) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter643 : ¬NoShared 643 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p413443 (by decide +kernel))
    (positive 7 3 p413443 (by decide +kernel))

theorem span643 {m : ℕ} (lo : 643 ≤ m) (hi : m < 647) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 643
  · simpa only [same] using counter643
  · exact False.elim (no_prime_in_gap (start:=644) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter647 : ¬NoShared 647 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p418603 (by decide +kernel))
    (positive 7 3 p418603 (by decide +kernel))

theorem span647 {m : ℕ} (lo : 647 ≤ m) (hi : m < 653) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 647
  · simpa only [same] using counter647
  · exact False.elim (no_prime_in_gap (start:=648) (ds:=[2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter653 : ¬NoShared 653 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p426407 (by decide +kernel))
    (positive 2 3 p426407 (by decide +kernel))

theorem span653 {m : ℕ} (lo : 653 ≤ m) (hi : m < 659) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 653
  · simpa only [same] using counter653
  · exact False.elim (no_prime_in_gap (start:=654) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter659 : ¬NoShared 659 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p434267 (by decide +kernel))
    (positive 8 3 p434267 (by decide +kernel))

theorem span659 {m : ℕ} (lo : 659 ≤ m) (hi : m < 661) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 659
  · simpa only [same] using counter659
  · exact False.elim (no_prime_in_gap (start:=660) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter661 : ¬NoShared 661 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p436913 (by decide +kernel))
    (positive 3 4 p436913 (by decide +kernel))

theorem span661 {m : ℕ} (lo : 661 ≤ m) (hi : m < 673) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 661
  · simpa only [same] using counter661
  · exact False.elim (no_prime_in_gap (start:=662) (ds:=[2,3,2,5,2,23,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter673 : ¬NoShared 673 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p452923 (by decide +kernel))
    (positive 7 3 p452923 (by decide +kernel))

theorem span673 {m : ℕ} (lo : 673 ≤ m) (hi : m < 677) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 673
  · simpa only [same] using counter673
  · exact False.elim (no_prime_in_gap (start:=674) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter677 : ¬NoShared 677 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p458327 (by decide +kernel))
    (positive 2 3 p458327 (by decide +kernel))

theorem span677 {m : ℕ} (lo : 677 ≤ m) (hi : m < 683) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 677
  · simpa only [same] using counter677
  · exact False.elim (no_prime_in_gap (start:=678) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter683 : ¬NoShared 683 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p466483 (by decide +kernel))
    (positive 7 3 p466483 (by decide +kernel))

theorem span683 {m : ℕ} (lo : 683 ≤ m) (hi : m < 691) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 683
  · simpa only [same] using counter683
  · exact False.elim (no_prime_in_gap (start:=684) (ds:=[2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter691 : ¬NoShared 691 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 7 p477313 (by decide +kernel))
    (positive 3 7 p477313 (by decide +kernel))

theorem span691 {m : ℕ} (lo : 691 ≤ m) (hi : m < 701) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 691
  · simpa only [same] using counter691
  · exact False.elim (no_prime_in_gap (start:=692) (ds:=[2,3,2,5,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter701 : ¬NoShared 701 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p491377 (by decide +kernel))
    (positive 3 5 p491377 (by decide +kernel))

theorem span701 {m : ℕ} (lo : 701 ≤ m) (hi : m < 709) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 701
  · simpa only [same] using counter701
  · exact False.elim (no_prime_in_gap (start:=702) (ds:=[2,19,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
