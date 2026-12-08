import AdjacentEightKernel
import Adj3200001X3220000P232
import Adj3200001X3220000P233

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3204893 : List Entry := [⟨2,11,4,10271339141353⟩,⟨3,15,2,10271339140841⟩,⟨11,4,9,10271339140301⟩,⟨27,5,6,10271339141407⟩,⟨2,7,7,10271339141269⟩,⟨3,21,10,10271339127481⟩,⟨11,13,12,10271339120491⟩,⟨27,18,11,10271339130971⟩]
private theorem at3204893 : Packed 3204893 :=
  packed_of_table table3204893 (by decide +kernel) ⟨p10271339141353,p10271339140841,p10271339140301,p10271339141407,p10271339141269,p10271339127481,p10271339120491,p10271339130971,True.intro⟩ (by decide +kernel)

theorem span3204893 {m : ℕ} (lo : 3204893 ≤ m) (hi : m < 3204899) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204893
  · simpa only [same] using at3204893
  · exact False.elim (no_prime_in_gap (start:=3204894) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204899 : List Entry := [⟨2,4,2,10271377600199⟩,⟨3,11,6,10271377600051⟩,⟨11,9,8,10271377599737⟩,⟨27,15,7,10271377599449⟩,⟨2,2,10,10271377597177⟩,⟨3,14,3,10271377599823⟩,⟨11,18,4,10271377597619⟩,⟨27,19,12,10271377575311⟩]
private theorem at3204899 : Packed 3204899 :=
  packed_of_table table3204899 (by decide +kernel) ⟨p10271377600199,p10271377600051,p10271377599737,p10271377599449,p10271377597177,p10271377599823,p10271377597619,p10271377575311,True.intro⟩ (by decide +kernel)

theorem span3204899 {m : ℕ} (lo : 3204899 ≤ m) (hi : m < 3204907) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204899
  · simpa only [same] using at3204899
  · exact False.elim (no_prime_in_gap (start:=3204900) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3204907 : List Entry := [⟨2,4,7,10271428878479⟩,⟨3,9,2,10271428878617⟩,⟨11,7,6,10271428878583⟩,⟨27,12,4,10271428878523⟩,⟨2,23,8,10271428849553⟩,⟨3,5,9,10271428877491⟩,⟨11,22,12,10271428840213⟩,⟨27,13,3,10271428878439⟩]
private theorem at3204907 : Packed 3204907 :=
  packed_of_table table3204907 (by decide +kernel) ⟨p10271428878479,p10271428878617,p10271428878583,p10271428878523,p10271428849553,p10271428877491,p10271428840213,p10271428878439,True.intro⟩ (by decide +kernel)

theorem span3204907 {m : ℕ} (lo : 3204907 ≤ m) (hi : m < 3204911) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204907
  · simpa only [same] using at3204907
  · exact False.elim (no_prime_in_gap (start:=3204908) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204911 : List Entry := [⟨2,2,4,10271454517913⟩,⟨3,17,9,10271454515171⟩,⟨11,12,5,10271454517763⟩,⟨27,5,6,10271454517879⟩,⟨2,11,8,10271454517393⟩,⟨3,9,11,10271454509969⟩,⟨11,15,2,10271454517321⟩,⟨27,14,3,10271454517567⟩]
private theorem at3204911 : Packed 3204911 :=
  packed_of_table table3204911 (by decide +kernel) ⟨p10271454517913,p10271454515171,p10271454517763,p10271454517879,p10271454517393,p10271454509969,p10271454517321,p10271454517567,True.intro⟩ (by decide +kernel)

theorem span3204911 {m : ℕ} (lo : 3204911 ≤ m) (hi : m < 3204913) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204911
  · simpa only [same] using at3204911
  · exact False.elim (no_prime_in_gap (start:=3204912) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3204913 : List Entry := [⟨2,4,7,10271467337399⟩,⟨3,6,8,10271467337123⟩,⟨11,10,9,10271467336369⟩,⟨27,11,3,10271467337503⟩,⟨2,17,2,10271467335973⟩,⟨3,22,6,10271467319797⟩,⟨11,9,10,10271467334521⟩,⟨27,15,13,10271467282697⟩]
private theorem at3204913 : Packed 3204913 :=
  packed_of_table table3204913 (by decide +kernel) ⟨p10271467337399,p10271467337123,p10271467336369,p10271467337503,p10271467335973,p10271467319797,p10271467334521,p10271467282697,True.intro⟩ (by decide +kernel)

theorem span3204913 {m : ℕ} (lo : 3204913 ≤ m) (hi : m < 3204917) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204913
  · simpa only [same] using at3204913
  · exact False.elim (no_prime_in_gap (start:=3204914) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204917 : List Entry := [⟨2,11,4,10271492976793⟩,⟨3,17,3,10271492975291⟩,⟨11,2,9,10271492975743⟩,⟨27,6,5,10271492976883⟩,⟨2,8,11,10271492968949⟩,⟨3,15,10,10271492973257⟩,⟨11,20,6,10271492970071⟩,⟨27,18,2,10271492974331⟩]
private theorem at3204917 : Packed 3204917 :=
  packed_of_table table3204917 (by decide +kernel) ⟨p10271492976793,p10271492975291,p10271492975743,p10271492976883,p10271492968949,p10271492973257,p10271492970071,p10271492974331,True.intro⟩ (by decide +kernel)

theorem span3204917 {m : ℕ} (lo : 3204917 ≤ m) (hi : m < 3204937) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204917
  · simpa only [same] using at3204917
  · exact False.elim (no_prime_in_gap (start:=3204918) (ds:=[2,43,2,3,2,139,2,5,2,3,2,7,2,419,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3204937 : List Entry := [⟨2,11,8,10271621173441⟩,⟨3,5,3,10271621173963⟩,⟨11,4,9,10271621172821⟩,⟨27,6,11,10271621166067⟩,⟨2,25,10,10271621095921⟩,⟨3,9,7,10271621173769⟩,⟨11,7,12,10271621153231⟩,⟨27,21,2,10271621163049⟩]
private theorem at3204937 : Packed 3204937 :=
  packed_of_table table3204937 (by decide +kernel) ⟨p10271621173441,p10271621173963,p10271621172821,p10271621166067,p10271621095921,p10271621173769,p10271621153231,p10271621163049,True.intro⟩ (by decide +kernel)

theorem span3204937 {m : ℕ} (lo : 3204937 ≤ m) (hi : m < 3204953) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204937
  · simpa only [same] using at3204937
  · exact False.elim (no_prime_in_gap (start:=3204938) (ds:=[2,3,2,457,2,7,2,3,2,487,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204953 : List Entry := [⟨2,2,4,10271723732201⟩,⟨3,15,2,10271723731601⟩,⟨11,6,8,10271723731771⟩,⟨27,9,7,10271723732033⟩,⟨2,16,10,10271723728199⟩,⟨3,10,9,10271723731001⟩,⟨11,13,12,10271723711251⟩,⟨27,19,3,10271723728051⟩]
private theorem at3204953 : Packed 3204953 :=
  packed_of_table table3204953 (by decide +kernel) ⟨p10271723732201,p10271723731601,p10271723731771,p10271723732033,p10271723728199,p10271723731001,p10271723711251,p10271723728051,True.intro⟩ (by decide +kernel)

theorem span3204953 {m : ℕ} (lo : 3204953 ≤ m) (hi : m < 3204961) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204953
  · simpa only [same] using at3204953
  · exact False.elim (no_prime_in_gap (start:=3204954) (ds:=[2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3204961 : List Entry := [⟨2,2,10,10271775008497⟩,⟨3,13,3,10271775011287⟩,⟨11,9,5,10271775011473⟩,⟨27,10,6,10271775011429⟩,⟨2,4,13,10271774957231⟩,⟨3,11,9,10271775010279⟩,⟨11,15,8,10271775010481⟩,⟨27,6,11,10271775003619⟩]
private theorem at3204961 : Packed 3204961 :=
  packed_of_table table3204961 (by decide +kernel) ⟨p10271775008497,p10271775011287,p10271775011473,p10271775011429,p10271774957231,p10271775010279,p10271775010481,p10271775003619,True.intro⟩ (by decide +kernel)

theorem span3204961 {m : ℕ} (lo : 3204961 ≤ m) (hi : m < 3204973) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204961
  · simpa only [same] using at3204961
  · exact False.elim (no_prime_in_gap (start:=3204962) (ds:=[2,3,2,5,2,181,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3204973 : List Entry := [⟨2,7,4,10271851930709⟩,⟨3,6,5,10271851930699⟩,⟨11,4,6,10271851930673⟩,⟨27,3,8,10271851930313⟩,⟨2,10,7,10271851930507⟩,⟨3,15,10,10271851927097⟩,⟨11,9,16,10271850956537⟩,⟨27,18,2,10271851928171⟩]
private theorem at3204973 : Packed 3204973 :=
  packed_of_table table3204973 (by decide +kernel) ⟨p10271851930709,p10271851930699,p10271851930673,p10271851930313,p10271851930507,p10271851927097,p10271850956537,p10271851928171,True.intro⟩ (by decide +kernel)

theorem span3204973 {m : ℕ} (lo : 3204973 ≤ m) (hi : m < 3204983) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204973
  · simpa only [same] using at3204973
  · exact False.elim (no_prime_in_gap (start:=3204974) (ds:=[2,3,2,19,2,89,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
