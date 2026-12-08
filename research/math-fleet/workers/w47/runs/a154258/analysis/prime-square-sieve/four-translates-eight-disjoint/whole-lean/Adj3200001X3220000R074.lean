import AdjacentEightKernel
import Adj3200001X3220000P265
import Adj3200001X3220000P266

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3210667 : List Entry := [⟨2,7,4,10308382584869⟩,⟨3,5,3,10308382584883⟩,⟨11,13,12,10308382563931⟩,⟨27,15,5,10308382584281⟩,⟨2,17,2,10308382583293⟩,⟨3,6,10,10308382581859⟩,⟨11,25,6,10308382509811⟩,⟨27,24,8,10308382538107⟩]
private theorem at3210667 : Packed 3210667 :=
  packed_of_table table3210667 (by decide +kernel) ⟨p10308382584869,p10308382584883,p10308382563931,p10308382584281,p10308382583293,p10308382581859,p10308382509811,p10308382538107,True.intro⟩ (by decide +kernel)

theorem span3210667 {m : ℕ} (lo : 3210667 ≤ m) (hi : m < 3210673) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210667
  · simpa only [same] using at3210667
  · exact False.elim (no_prime_in_gap (start:=3210668) (ds:=[2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3210673 : List Entry := [⟨2,8,7,10308421112741⟩,⟨3,5,6,10308421112863⟩,⟨11,12,5,10308421112771⟩,⟨27,7,9,10308421111787⟩,⟨2,17,8,10308421110893⟩,⟨3,11,12,10308421092107⟩,⟨11,15,2,10308421112329⟩,⟨27,6,10,10308421109923⟩]
private theorem at3210673 : Packed 3210673 :=
  packed_of_table table3210673 (by decide +kernel) ⟨p10308421112741,p10308421112863,p10308421112771,p10308421111787,p10308421110893,p10308421092107,p10308421112329,p10308421109923,True.intro⟩ (by decide +kernel)

theorem span3210673 {m : ℕ} (lo : 3210673 ≤ m) (hi : m < 3210703) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210673
  · simpa only [same] using at3210673
  · exact False.elim (no_prime_in_gap (start:=3210674) (ds:=[2,3,2,19,2,131,2,3,2,7,2,5,2,3,2,83,2,11,2,3,2,5,2,7,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3210703 : List Entry := [⟨2,7,4,10308613754189⟩,⟨3,9,7,10308613754009⟩,⟨11,3,8,10308613753777⟩,⟨27,6,11,10308613746307⟩,⟨2,16,5,10308613753199⟩,⟨3,5,9,10308613753051⟩,⟨11,17,6,10308613752559⟩,⟨27,8,12,10308613733479⟩]
private theorem at3210703 : Packed 3210703 :=
  packed_of_table table3210703 (by decide +kernel) ⟨p10308613754189,p10308613754009,p10308613753777,p10308613746307,p10308613753199,p10308613753051,p10308613752559,p10308613733479,True.intro⟩ (by decide +kernel)

theorem span3210703 {m : ℕ} (lo : 3210703 ≤ m) (hi : m < 3210709) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210703
  · simpa only [same] using at3210703
  · exact False.elim (no_prime_in_gap (start:=3210704) (ds:=[2,3,2,67,2]) (by decide +kernel) (by omega) hi prime)

private def table3210709 : List Entry := [⟨2,7,4,10308652282661⟩,⟨3,2,9,10308652281527⟩,⟨11,8,3,10308652282667⟩,⟨27,6,8,10308652282259⟩,⟨2,10,5,10308652282603⟩,⟨3,19,6,10308652278439⟩,⟨11,15,7,10308652281913⟩,⟨27,9,10,10308652279649⟩]
private theorem at3210709 : Packed 3210709 :=
  packed_of_table table3210709 (by decide +kernel) ⟨p10308652282661,p10308652281527,p10308652282667,p10308652282259,p10308652282603,p10308652278439,p10308652281913,p10308652279649,True.intro⟩ (by decide +kernel)

theorem span3210709 {m : ℕ} (lo : 3210709 ≤ m) (hi : m < 3210719) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210709
  · simpa only [same] using at3210709
  · exact False.elim (no_prime_in_gap (start:=3210710) (ds:=[2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210719 : List Entry := [⟨2,5,8,10308716496517⟩,⟨3,14,6,10308716496523⟩,⟨11,9,5,10308716496913⟩,⟨27,13,3,10308716496751⟩,⟨2,2,10,10308716493937⟩,⟨3,18,11,10308716486459⟩,⟨11,15,7,10308716496193⟩,⟨27,22,9,10308716478121⟩]
private theorem at3210719 : Packed 3210719 :=
  packed_of_table table3210719 (by decide +kernel) ⟨p10308716496517,p10308716496523,p10308716496913,p10308716496751,p10308716493937,p10308716486459,p10308716496193,p10308716478121,True.intro⟩ (by decide +kernel)

theorem span3210719 {m : ℕ} (lo : 3210719 ≤ m) (hi : m < 3210743) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210719
  · simpa only [same] using at3210719
  · exact False.elim (no_prime_in_gap (start:=3210720) (ds:=[2,59,2,3,2,5,2,13,2,3,2,23,2,571,2,3,2,479,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210743 : List Entry := [⟨2,2,8,10308870611609⟩,⟨3,11,6,10308870611899⟩,⟨11,12,7,10308870611747⟩,⟨27,13,3,10308870611839⟩,⟨2,17,2,10308870610453⟩,⟨3,27,11,10308870407713⟩,⟨11,15,4,10308870611441⟩,⟨27,6,10,10308870609043⟩]
private theorem at3210743 : Packed 3210743 :=
  packed_of_table table3210743 (by decide +kernel) ⟨p10308870611609,p10308870611899,p10308870611747,p10308870611839,p10308870610453,p10308870407713,p10308870611441,p10308870609043,True.intro⟩ (by decide +kernel)

theorem span3210743 {m : ℕ} (lo : 3210743 ≤ m) (hi : m < 3210803) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210743
  · simpa only [same] using at3210743
  · exact False.elim (no_prime_in_gap (start:=3210744) (ds:=[2,5,2,3,2,37,2,41,2,3,2,5,2,11,2,3,2,139,2,31,2,3,2,7,2,641,2,3,2,17,2,5,2,3,2,11,2,7,2,3,2,5,2,211,2,3,2,19,2,29,2,3,2,79,2,449,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210803 : List Entry := [⟨2,5,4,10309255904797⟩,⟨3,3,7,10309255904641⟩,⟨11,20,6,10309255897991⟩,⟨27,18,11,10309255894331⟩,⟨2,2,8,10309255904369⟩,⟨3,14,9,10309255903279⟩,⟨11,24,5,10309255858427⟩,⟨27,4,12,10309255884097⟩]
private theorem at3210803 : Packed 3210803 :=
  packed_of_table table3210803 (by decide +kernel) ⟨p10309255904797,p10309255904641,p10309255897991,p10309255894331,p10309255904369,p10309255903279,p10309255858427,p10309255884097,True.intro⟩ (by decide +kernel)

theorem span3210803 {m : ℕ} (lo : 3210803 ≤ m) (hi : m < 3210817) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210803
  · simpa only [same] using at3210803
  · exact False.elim (no_prime_in_gap (start:=3210804) (ds:=[2,5,2,3,2,7,2,1213,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3210817 : List Entry := [⟨2,7,4,10309345807469⟩,⟨3,11,3,10309345807399⟩,⟨11,9,5,10309345807441⟩,⟨27,2,6,10309345807451⟩,⟨2,10,10,10309345804411⟩,⟨3,6,8,10309345807043⟩,⟨11,8,9,10309345806323⟩,⟨27,14,12,10309345786403⟩]
private theorem at3210817 : Packed 3210817 :=
  packed_of_table table3210817 (by decide +kernel) ⟨p10309345807469,p10309345807399,p10309345807441,p10309345807451,p10309345804411,p10309345807043,p10309345806323,p10309345786403,True.intro⟩ (by decide +kernel)

theorem span3210817 {m : ℕ} (lo : 3210817 ≤ m) (hi : m < 3210821) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210817
  · simpa only [same] using at3210817
  · exact False.elim (no_prime_in_gap (start:=3210818) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210821 : List Entry := [⟨2,5,4,10309371494029⟩,⟨3,11,6,10309371493891⟩,⟨11,3,8,10309371493609⟩,⟨27,2,9,10309371492911⟩,⟨2,8,2,10309371494021⟩,⟨3,18,7,10309371491291⟩,⟨11,9,11,10309371486097⟩,⟨27,17,3,10309371492467⟩]
private theorem at3210821 : Packed 3210821 :=
  packed_of_table table3210821 (by decide +kernel) ⟨p10309371494029,p10309371493891,p10309371493609,p10309371492911,p10309371494021,p10309371491291,p10309371486097,p10309371492467,True.intro⟩ (by decide +kernel)

theorem span3210821 {m : ℕ} (lo : 3210821 ≤ m) (hi : m < 3210827) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210821
  · simpa only [same] using at3210821
  · exact False.elim (no_prime_in_gap (start:=3210822) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210827 : List Entry := [⟨2,7,4,10309410023909⟩,⟨3,11,6,10309410023779⟩,⟨11,9,10,10309410020881⟩,⟨27,13,9,10309410022567⟩,⟨2,8,7,10309410023741⟩,⟨3,3,8,10309410023489⟩,⟨11,2,12,10309410003203⟩,⟨27,18,11,10309410013451⟩]
private theorem at3210827 : Packed 3210827 :=
  packed_of_table table3210827 (by decide +kernel) ⟨p10309410023909,p10309410023779,p10309410020881,p10309410022567,p10309410023741,p10309410023489,p10309410003203,p10309410013451,True.intro⟩ (by decide +kernel)

theorem span3210827 {m : ℕ} (lo : 3210827 ≤ m) (hi : m < 3210847) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210827
  · simpa only [same] using at3210827
  · exact False.elim (no_prime_in_gap (start:=3210828) (ds:=[2,19,2,3,2,41,2,5,2,3,2,59,2,17,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
