import AdjacentEightKernel
import Adj3200001X3220000P214
import Adj3200001X3220000P215

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3201689 : List Entry := [⟨2,4,11,10250812444799⟩,⟨3,6,4,10250812452707⟩,⟨11,12,5,10250812452563⟩,⟨27,13,6,10250812452451⟩,⟨2,2,13,10250812398433⟩,⟨3,11,3,10250812452631⟩,⟨11,15,2,10250812452121⟩,⟨27,3,10,10250812449721⟩]
private theorem at3201689 : Packed 3201689 :=
  packed_of_table table3201689 (by decide +kernel) ⟨p10250812444799,p10250812452707,p10250812452563,p10250812452451,p10250812398433,p10250812452631,p10250812452121,p10250812449721,True.intro⟩ (by decide +kernel)

theorem span3201689 {m : ℕ} (lo : 3201689 ≤ m) (hi : m < 3201697) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201689
  · simpa only [same] using at3201689
  · exact False.elim (no_prime_in_gap (start:=3201690) (ds:=[2,1181,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3201697 : List Entry := [⟨2,4,5,10250863679783⟩,⟨3,10,3,10250863679753⟩,⟨11,15,4,10250863679201⟩,⟨27,11,9,10250863678591⟩,⟨2,2,8,10250863679369⟩,⟨3,18,11,10250863669307⟩,⟨11,5,12,10250863659079⟩,⟨27,6,13,10250863625539⟩]
private theorem at3201697 : Packed 3201697 :=
  packed_of_table table3201697 (by decide +kernel) ⟨p10250863679783,p10250863679753,p10250863679201,p10250863678591,p10250863679369,p10250863669307,p10250863659079,p10250863625539,True.intro⟩ (by decide +kernel)

theorem span3201697 {m : ℕ} (lo : 3201697 ≤ m) (hi : m < 3201713) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201697
  · simpa only [same] using at3201697
  · exact False.elim (no_prime_in_gap (start:=3201698) (ds:=[2,3,2,157,2,307,2,3,2,61,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201713 : List Entry := [⟨2,2,4,10250966134361⟩,⟨3,9,2,10250966134337⟩,⟨11,15,8,10250966133329⟩,⟨27,5,6,10250966134327⟩,⟨2,7,10,10250966131333⟩,⟨3,17,9,10250966131619⟩,⟨11,23,3,10250966105719⟩,⟨27,18,5,10250966131787⟩]
private theorem at3201713 : Packed 3201713 :=
  packed_of_table table3201713 (by decide +kernel) ⟨p10250966134361,p10250966134337,p10250966133329,p10250966134327,p10250966131333,p10250966131619,p10250966105719,p10250966131787,True.intro⟩ (by decide +kernel)

theorem span3201713 {m : ℕ} (lo : 3201713 ≤ m) (hi : m < 3201719) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201713
  · simpa only [same] using at3201713
  · exact False.elim (no_prime_in_gap (start:=3201714) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201719 : List Entry := [⟨2,5,4,10251004554949⟩,⟨3,11,3,10251004554871⟩,⟨11,3,8,10251004554529⟩,⟨27,7,6,10251004554911⟩,⟨2,10,10,10251004551883⟩,⟨3,21,7,10251004543849⟩,⟨11,15,2,10251004554361⟩,⟨27,13,9,10251004553599⟩]
private theorem at3201719 : Packed 3201719 :=
  packed_of_table table3201719 (by decide +kernel) ⟨p10251004554949,p10251004554871,p10251004554529,p10251004554911,p10251004551883,p10251004543849,p10251004554361,p10251004553599,True.intro⟩ (by decide +kernel)

theorem span3201719 {m : ℕ} (lo : 3201719 ≤ m) (hi : m < 3201727) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201719
  · simpa only [same] using at3201719
  · exact False.elim (no_prime_in_gap (start:=3201720) (ds:=[2,37,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3201727 : List Entry := [⟨2,10,7,10251055782307⟩,⟨3,15,10,10251055778897⟩,⟨11,2,12,10251055761803⟩,⟨27,9,5,10251055782497⟩,⟨2,20,13,10251055721477⟩,⟨3,19,6,10251055778287⟩,⟨11,24,2,10251055736171⟩,⟨27,11,3,10251055782463⟩]
private theorem at3201727 : Packed 3201727 :=
  packed_of_table table3201727 (by decide +kernel) ⟨p10251055782307,p10251055778897,p10251055761803,p10251055782497,p10251055721477,p10251055778287,p10251055736171,p10251055782463,True.intro⟩ (by decide +kernel)

theorem span3201727 {m : ℕ} (lo : 3201727 ≤ m) (hi : m < 3201743) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201727
  · simpa only [same] using at3201727
  · exact False.elim (no_prime_in_gap (start:=3201728) (ds:=[2,3,2,13,2,191,2,3,2,7,2,1163,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201743 : List Entry := [⟨2,5,4,10251158238037⟩,⟨3,10,9,10251158236841⟩,⟨11,6,8,10251158237611⟩,⟨27,2,6,10251158238011⟩,⟨2,8,2,10251158238029⟩,⟨3,18,5,10251158235443⟩,⟨11,24,7,10251158191523⟩,⟨27,13,3,10251158237839⟩]
private theorem at3201743 : Packed 3201743 :=
  packed_of_table table3201743 (by decide +kernel) ⟨p10251158238037,p10251158236841,p10251158237611,p10251158238011,p10251158238029,p10251158235443,p10251158191523,p10251158237839,True.intro⟩ (by decide +kernel)

theorem span3201743 {m : ℕ} (lo : 3201743 ≤ m) (hi : m < 3201749) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201743
  · simpa only [same] using at3201743
  · exact False.elim (no_prime_in_gap (start:=3201744) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201749 : List Entry := [⟨2,2,4,10251196658993⟩,⟨3,3,5,10251196658977⟩,⟨11,18,2,10251196656427⟩,⟨27,10,6,10251196658909⟩,⟨2,5,8,10251196658557⟩,⟨3,15,10,10251196655369⟩,⟨11,23,3,10251196630351⟩,⟨27,11,9,10251196657783⟩]
private theorem at3201749 : Packed 3201749 :=
  packed_of_table table3201749 (by decide +kernel) ⟨p10251196658993,p10251196658977,p10251196656427,p10251196658909,p10251196658557,p10251196655369,p10251196630351,p10251196657783,True.intro⟩ (by decide +kernel)

theorem span3201749 {m : ℕ} (lo : 3201749 ≤ m) (hi : m < 3201767) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201749
  · simpa only [same] using at3201749
  · exact False.elim (no_prime_in_gap (start:=3201750) (ds:=[2,7,2,3,2,5,2,13,2,3,2,23,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201767 : List Entry := [⟨2,4,7,10251311922119⟩,⟨3,5,3,10251311922283⟩,⟨11,17,6,10251311920639⟩,⟨27,21,4,10251311911361⟩,⟨2,2,8,10251311921849⟩,⟨3,6,5,10251311922259⟩,⟨11,18,13,10251311865427⟩,⟨27,26,15,10251311428823⟩]
private theorem at3201767 : Packed 3201767 :=
  packed_of_table table3201767 (by decide +kernel) ⟨p10251311922119,p10251311922283,p10251311920639,p10251311911361,p10251311921849,p10251311922259,p10251311865427,p10251311428823,True.intro⟩ (by decide +kernel)

theorem span3201767 {m : ℕ} (lo : 3201767 ≤ m) (hi : m < 3201787) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201767
  · simpa only [same] using at3201767
  · exact False.elim (no_prime_in_gap (start:=3201768) (ds:=[2,347,2,3,2,31,2,5,2,3,2,7,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3201787 : List Entry := [⟨2,13,8,10251439992697⟩,⟨3,14,6,10251439992931⟩,⟨11,16,3,10251439992389⟩,⟨27,9,11,10251439985441⟩,⟨2,2,14,10251439851241⟩,⟨3,15,7,10251439992593⟩,⟨11,8,9,10251439992203⟩,⟨27,21,2,10251439982449⟩]
private theorem at3201787 : Packed 3201787 :=
  packed_of_table table3201787 (by decide +kernel) ⟨p10251439992697,p10251439992931,p10251439992389,p10251439985441,p10251439851241,p10251439992593,p10251439992203,p10251439982449,True.intro⟩ (by decide +kernel)

theorem span3201787 {m : ℕ} (lo : 3201787 ≤ m) (hi : m < 3201799) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201787
  · simpa only [same] using at3201787
  · exact False.elim (no_prime_in_gap (start:=3201788) (ds:=[2,3,2,79,2,7,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3201799 : List Entry := [⟨2,4,2,10251516836399⟩,⟨3,3,5,10251516836377⟩,⟨11,15,8,10251516835361⟩,⟨27,6,11,10251516828499⟩,⟨2,10,4,10251516836339⟩,⟨3,2,9,10251516835247⟩,⟨11,20,3,10251516829643⟩,⟨27,8,12,10251516815671⟩]
private theorem at3201799 : Packed 3201799 :=
  packed_of_table table3201799 (by decide +kernel) ⟨p10251516836399,p10251516836377,p10251516835361,p10251516828499,p10251516836339,p10251516835247,p10251516829643,p10251516815671,True.intro⟩ (by decide +kernel)

theorem span3201799 {m : ℕ} (lo : 3201799 ≤ m) (hi : m < 3201817) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201799
  · simpa only [same] using at3201799
  · exact False.elim (no_prime_in_gap (start:=3201800) (ds:=[2,3,2,11,2,5,2,3,2,13,2,491,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
