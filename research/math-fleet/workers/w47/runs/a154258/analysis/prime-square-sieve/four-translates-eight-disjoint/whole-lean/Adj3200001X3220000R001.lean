import AdjacentEightKernel
import Adj3200001X3220000P205

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3200123 : List Entry := [⟨2,10,5,10240787215051⟩,⟨3,9,2,10240787215097⟩,⟨11,17,6,10240787213479⟩,⟨27,2,9,10240787213999⟩,⟨2,7,7,10240787214949⟩,⟨3,6,10,10240787212099⟩,⟨11,19,12,10240787190223⟩,⟨27,18,11,10240787204651⟩]
private theorem at3200123 : Packed 3200123 :=
  packed_of_table table3200123 (by decide +kernel) ⟨p10240787215051,p10240787215097,p10240787213479,p10240787213999,p10240787214949,p10240787212099,p10240787190223,p10240787204651,True.intro⟩ (by decide +kernel)

theorem span3200123 {m : ℕ} (lo : 3200123 ≤ m) (hi : m < 3200129) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200123
  · simpa only [same] using at3200123
  · exact False.elim (no_prime_in_gap (start:=3200124) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200129 : List Entry := [⟨2,2,4,10240825616633⟩,⟨3,6,5,10240825616611⟩,⟨11,7,9,10240825615483⟩,⟨27,12,8,10240825616083⟩,⟨2,8,2,10240825616621⟩,⟨3,13,3,10240825616407⟩,⟨11,18,7,10240825613899⟩,⟨27,9,10,10240825613609⟩]
private theorem at3200129 : Packed 3200129 :=
  packed_of_table table3200129 (by decide +kernel) ⟨p10240825616633,p10240825616611,p10240825615483,p10240825616083,p10240825616621,p10240825616407,p10240825613899,p10240825613609,True.intro⟩ (by decide +kernel)

theorem span3200129 {m : ℕ} (lo : 3200129 ≤ m) (hi : m < 3200137) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200129
  · simpa only [same] using at3200129
  · exact False.elim (no_prime_in_gap (start:=3200130) (ds:=[2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3200137 : List Entry := [⟨2,8,2,10240876818749⟩,⟨3,3,11,10240876810849⟩,⟨11,10,6,10240876818661⟩,⟨27,7,9,10240876817627⟩,⟨2,11,4,10240876818673⟩,⟨3,13,12,10240876797803⟩,⟨11,15,7,10240876818001⟩,⟨27,9,10,10240876815737⟩]
private theorem at3200137 : Packed 3200137 :=
  packed_of_table table3200137 (by decide +kernel) ⟨p10240876818749,p10240876810849,p10240876818661,p10240876817627,p10240876818673,p10240876797803,p10240876818001,p10240876815737,True.intro⟩ (by decide +kernel)

theorem span3200137 {m : ℕ} (lo : 3200137 ≤ m) (hi : m < 3200149) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200137
  · simpa only [same] using at3200137
  · exact False.elim (no_prime_in_gap (start:=3200138) (ds:=[2,3,2,7,2,151,2,3,2,1367,2]) (by decide +kernel) (by omega) hi prime)

private def table3200149 : List Entry := [⟨2,8,5,10240953622157⟩,⟨3,9,2,10240953622169⟩,⟨11,10,6,10240953622093⟩,⟨27,15,7,10240953621449⟩,⟨2,2,13,10240953567913⟩,⟨3,3,8,10240953621761⟩,⟨11,16,3,10240953621221⟩,⟨27,19,9,10240953616891⟩]
private theorem at3200149 : Packed 3200149 :=
  packed_of_table table3200149 (by decide +kernel) ⟨p10240953622157,p10240953622169,p10240953622093,p10240953621449,p10240953567913,p10240953621761,p10240953621221,p10240953616891,True.intro⟩ (by decide +kernel)

theorem span3200149 {m : ℕ} (lo : 3200149 ≤ m) (hi : m < 3200159) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200149
  · simpa only [same] using at3200149
  · exact False.elim (no_prime_in_gap (start:=3200150) (ds:=[2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200159 : List Entry := [⟨2,2,8,10241017624841⟩,⟨3,11,3,10241017625191⟩,⟨11,10,6,10241017625173⟩,⟨27,5,9,10241017624147⟩,⟨2,20,5,10241017618493⟩,⟨3,18,7,10241017622531⟩,⟨11,15,2,10241017624681⟩,⟨27,3,10,10241017622281⟩]
private theorem at3200159 : Packed 3200159 :=
  packed_of_table table3200159 (by decide +kernel) ⟨p10241017624841,p10241017625191,p10241017625173,p10241017624147,p10241017618493,p10241017622531,p10241017624681,p10241017622281,True.intro⟩ (by decide +kernel)

theorem span3200159 {m : ℕ} (lo : 3200159 ≤ m) (hi : m < 3200177) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200159
  · simpa only [same] using at3200159
  · exact False.elim (no_prime_in_gap (start:=3200160) (ds:=[2,31,2,3,2,5,2,37,2,3,2,13,2,41,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200177 : List Entry := [⟨2,16,5,10241132830319⟩,⟨3,10,3,10241132831273⟩,⟨11,3,8,10241132830897⟩,⟨27,12,4,10241132831203⟩,⟨2,7,10,10241132828293⟩,⟨3,11,9,10241132830087⟩,⟨11,17,6,10241132829679⟩,⟨27,18,7,10241132828603⟩]
private theorem at3200177 : Packed 3200177 :=
  packed_of_table table3200177 (by decide +kernel) ⟨p10241132830319,p10241132831273,p10241132830897,p10241132831203,p10241132828293,p10241132830087,p10241132829679,p10241132828603,True.intro⟩ (by decide +kernel)

theorem span3200177 {m : ℕ} (lo : 3200177 ≤ m) (hi : m < 3200191) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200177
  · simpa only [same] using at3200177
  · exact False.elim (no_prime_in_gap (start:=3200178) (ds:=[2,29,2,3,2,7,2,5,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3200191 : List Entry := [⟨2,10,2,10241222436427⟩,⟨3,3,11,10241222428561⟩,⟨11,18,10,10241222430883⟩,⟨27,23,3,10241222407847⟩,⟨2,13,8,10241222435809⟩,⟨3,8,12,10241222415727⟩,⟨11,9,13,10241222382169⟩,⟨27,6,16,10241221462331⟩]
private theorem at3200191 : Packed 3200191 :=
  packed_of_table table3200191 (by decide +kernel) ⟨p10241222436427,p10241222428561,p10241222430883,p10241222407847,p10241222435809,p10241222415727,p10241222382169,p10241221462331,True.intro⟩ (by decide +kernel)

theorem span3200191 {m : ℕ} (lo : 3200191 ≤ m) (hi : m < 3200201) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200191
  · simpa only [same] using at3200191
  · exact False.elim (no_prime_in_gap (start:=3200192) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200201 : List Entry := [⟨2,2,4,10241286440393⟩,⟨3,9,2,10241286440369⟩,⟨11,10,3,10241286440353⟩,⟨27,13,9,10241286439039⟩,⟨2,16,10,10241286436391⟩,⟨3,3,8,10241286439961⟩,⟨11,8,6,10241286440327⟩,⟨27,6,11,10241286432499⟩]
private theorem at3200201 : Packed 3200201 :=
  packed_of_table table3200201 (by decide +kernel) ⟨p10241286440393,p10241286440369,p10241286440353,p10241286439039,p10241286436391,p10241286439961,p10241286440327,p10241286432499,True.intro⟩ (by decide +kernel)

theorem span3200201 {m : ℕ} (lo : 3200201 ≤ m) (hi : m < 3200203) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200201
  · simpa only [same] using at3200201
  · exact False.elim (no_prime_in_gap (start:=3200202) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3200203 : List Entry := [⟨2,5,4,10241299241197⟩,⟨3,14,3,10241299240831⟩,⟨11,6,8,10241299240771⟩,⟨27,11,9,10241299239991⟩,⟨2,7,7,10241299241029⟩,⟨3,15,5,10241299240577⟩,⟨11,9,10,10241299238161⟩,⟨27,3,11,10241299233313⟩]
private theorem at3200203 : Packed 3200203 :=
  packed_of_table table3200203 (by decide +kernel) ⟨p10241299241197,p10241299240831,p10241299240771,p10241299239991,p10241299241029,p10241299240577,p10241299238161,p10241299233313,True.intro⟩ (by decide +kernel)

theorem span3200203 {m : ℕ} (lo : 3200203 ≤ m) (hi : m < 3200207) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200203
  · simpa only [same] using at3200203
  · exact False.elim (no_prime_in_gap (start:=3200204) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200207 : List Entry := [⟨2,7,7,10241324842669⟩,⟨3,6,8,10241324842403⟩,⟨11,16,6,10241324841809⟩,⟨27,15,10,10241324839241⟩,⟨2,4,11,10241324834927⟩,⟨3,21,4,10241324831897⟩,⟨11,2,9,10241324841703⟩,⟨27,19,3,10241324838691⟩]
private theorem at3200207 : Packed 3200207 :=
  packed_of_table table3200207 (by decide +kernel) ⟨p10241324842669,p10241324842403,p10241324841809,p10241324839241,p10241324834927,p10241324831897,p10241324841703,p10241324838691,True.intro⟩ (by decide +kernel)

theorem span3200207 {m : ℕ} (lo : 3200207 ≤ m) (hi : m < 3200209) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200207
  · simpa only [same] using at3200207
  · exact False.elim (no_prime_in_gap (start:=3200208) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
