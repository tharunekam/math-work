import FourSetWitness
import FourProofP013

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

private theorem counter797 : ¬NoShared 797 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p635207 (by decide +kernel))
    (positive 2 3 p635207 (by decide +kernel))

theorem span797 {m : ℕ} (lo : 797 ≤ m) (hi : m < 809) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 797
  · simpa only [same] using counter797
  · exact False.elim (no_prime_in_gap (start:=798) (ds:=[2,17,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter809 : ¬NoShared 809 :=
  overlap (k:=0) (l:=2) (by decide +kernel)
    (positive 10 2 p654427 (by decide +kernel))
    (positive 2 6 p654427 (by decide +kernel))

theorem span809 {m : ℕ} (lo : 809 ≤ m) (hi : m < 811) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 809
  · simpa only [same] using counter809
  · exact False.elim (no_prime_in_gap (start:=810) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter811 : ¬NoShared 811 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p657719 (by decide +kernel))
    (positive 2 3 p657719 (by decide +kernel))

theorem span811 {m : ℕ} (lo : 811 ≤ m) (hi : m < 821) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 811
  · simpa only [same] using counter811
  · exact False.elim (no_prime_in_gap (start:=812) (ds:=[2,3,2,5,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter821 : ¬NoShared 821 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 5 p674017 (by decide +kernel))
    (positive 3 5 p674017 (by decide +kernel))

theorem span821 {m : ℕ} (lo : 821 ≤ m) (hi : m < 823) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 821
  · simpa only [same] using counter821
  · exact False.elim (no_prime_in_gap (start:=822) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter823 : ¬NoShared 823 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p677323 (by decide +kernel))
    (positive 7 3 p677323 (by decide +kernel))

theorem span823 {m : ℕ} (lo : 823 ≤ m) (hi : m < 827) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 823
  · simpa only [same] using counter823
  · exact False.elim (no_prime_in_gap (start:=824) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter827 : ¬NoShared 827 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p683923 (by decide +kernel))
    (positive 7 3 p683923 (by decide +kernel))

theorem span827 {m : ℕ} (lo : 827 ≤ m) (hi : m < 829) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 827
  · simpa only [same] using counter827
  · exact False.elim (no_prime_in_gap (start:=828) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter829 : ¬NoShared 829 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p687233 (by decide +kernel))
    (positive 3 4 p687233 (by decide +kernel))

theorem span829 {m : ℕ} (lo : 829 ≤ m) (hi : m < 839) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 829
  · simpa only [same] using counter829
  · exact False.elim (no_prime_in_gap (start:=830) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter839 : ¬NoShared 839 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 7 3 p703907 (by decide +kernel))
    (positive 8 3 p703907 (by decide +kernel))

theorem span839 {m : ℕ} (lo : 839 ≤ m) (hi : m < 853) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 839
  · simpa only [same] using counter839
  · exact False.elim (no_prime_in_gap (start:=840) (ds:=[2,29,2,3,2,5,2,7,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter853 : ¬NoShared 853 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 9 2 p727577 (by decide +kernel))
    (positive 9 4 p727577 (by decide +kernel))

theorem span853 {m : ℕ} (lo : 853 ≤ m) (hi : m < 857) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 853
  · simpa only [same] using counter853
  · exact False.elim (no_prime_in_gap (start:=854) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter857 : ¬NoShared 857 :=
  overlap (k:=1) (l:=2) (by decide +kernel)
    (positive 6 2 p734443 (by decide +kernel))
    (positive 7 3 p734443 (by decide +kernel))

theorem span857 {m : ℕ} (lo : 857 ≤ m) (hi : m < 859) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 857
  · simpa only [same] using counter857
  · exact False.elim (no_prime_in_gap (start:=858) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private theorem counter859 : ¬NoShared 859 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 2 4 p737873 (by decide +kernel))
    (positive 3 4 p737873 (by decide +kernel))

theorem span859 {m : ℕ} (lo : 859 ≤ m) (hi : m < 863) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 859
  · simpa only [same] using counter859
  · exact False.elim (no_prime_in_gap (start:=860) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private theorem counter863 : ¬NoShared 863 :=
  overlap (k:=0) (l:=1) (by decide +kernel)
    (positive 4 2 p744767 (by decide +kernel))
    (positive 2 3 p744767 (by decide +kernel))

theorem span863 {m : ℕ} (lo : 863 ≤ m) (hi : m < 877) (prime : Nat.Prime m) : ¬NoShared m := by
  by_cases same : m = 863
  · simpa only [same] using counter863
  · exact False.elim (no_prime_in_gap (start:=864) (ds:=[2,5,2,3,2,11,2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

end A154258.FourSetSeparation.Inventory
