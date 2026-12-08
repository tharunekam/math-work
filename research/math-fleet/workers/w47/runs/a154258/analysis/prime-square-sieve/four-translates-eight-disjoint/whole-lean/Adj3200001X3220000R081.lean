import AdjacentEightKernel
import Adj3200001X3220000P271
import Adj3200001X3220000P272

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3211723 : List Entry := [⟨2,7,8,10315164628277⟩,⟨3,5,6,10315164628663⟩,⟨11,15,11,10315164620209⟩,⟨27,13,9,10315164627367⟩,⟨2,16,2,10315164627743⟩,⟨3,9,10,10315164625673⟩,⟨11,12,14,10315164486467⟩,⟨27,19,3,10315164624571⟩]
private theorem at3211723 : Packed 3211723 :=
  packed_of_table table3211723 (by decide +kernel) ⟨p10315164628277,p10315164628663,p10315164620209,p10315164627367,p10315164627743,p10315164625673,p10315164486467,p10315164624571,True.intro⟩ (by decide +kernel)

theorem span3211723 {m : ℕ} (lo : 3211723 ≤ m) (hi : m < 3211739) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211723
  · simpa only [same] using at3211723
  · exact False.elim (no_prime_in_gap (start:=3211724) (ds:=[2,3,2,131,2,257,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211739 : List Entry := [⟨2,4,2,10315267404119⟩,⟨3,3,5,10315267404097⟩,⟨11,9,4,10315267404089⟩,⟨27,14,3,10315267403767⟩,⟨2,10,7,10315267403899⟩,⟨3,5,9,10315267402963⟩,⟨11,18,10,10315267398523⟩,⟨27,19,6,10315267399903⟩]
private theorem at3211739 : Packed 3211739 :=
  packed_of_table table3211739 (by decide +kernel) ⟨p10315267404119,p10315267404097,p10315267404089,p10315267403767,p10315267403899,p10315267402963,p10315267398523,p10315267399903,True.intro⟩ (by decide +kernel)

theorem span3211739 {m : ℕ} (lo : 3211739 ≤ m) (hi : m < 3211751) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211739
  · simpa only [same] using at3211739
  · exact False.elim (no_prime_in_gap (start:=3211740) (ds:=[2,13,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211751 : List Entry := [⟨2,7,8,10315344485549⟩,⟨3,21,4,10315344475049⟩,⟨11,12,5,10315344485843⟩,⟨27,5,6,10315344485959⟩,⟨2,2,11,10315344478081⟩,⟨3,26,3,10315344364607⟩,⟨11,15,7,10315344485233⟩,⟨27,3,10,10315344483001⟩]
private theorem at3211751 : Packed 3211751 :=
  packed_of_table table3211751 (by decide +kernel) ⟨p10315344485549,p10315344475049,p10315344485843,p10315344485959,p10315344478081,p10315344364607,p10315344485233,p10315344483001,True.intro⟩ (by decide +kernel)

theorem span3211751 {m : ℕ} (lo : 3211751 ≤ m) (hi : m < 3211753) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211751
  · simpa only [same] using at3211751
  · exact False.elim (no_prime_in_gap (start:=3211752) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3211753 : List Entry := [⟨2,16,5,10315357331999⟩,⟨3,11,6,10315357332859⟩,⟨11,10,3,10315357332961⟩,⟨27,12,8,10315357332451⟩,⟨2,4,13,10315357278719⟩,⟨3,14,9,10315357331479⟩,⟨11,5,12,10315357312279⟩,⟨27,18,2,10315357330451⟩]
private theorem at3211753 : Packed 3211753 :=
  packed_of_table table3211753 (by decide +kernel) ⟨p10315357331999,p10315357332859,p10315357332961,p10315357332451,p10315357278719,p10315357331479,p10315357312279,p10315357330451,True.intro⟩ (by decide +kernel)

theorem span3211753 {m : ℕ} (lo : 3211753 ≤ m) (hi : m < 3211757) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211753
  · simpa only [same] using at3211753
  · exact False.elim (no_prime_in_gap (start:=3211754) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211757 : List Entry := [⟨2,4,5,10315383027023⟩,⟨3,9,2,10315383027017⟩,⟨11,17,6,10315383025399⟩,⟨27,3,10,10315383024049⟩,⟨2,10,7,10315383026827⟩,⟨3,18,14,10315382882339⟩,⟨11,23,12,10315382977667⟩,⟨27,21,4,10315383016121⟩]
private theorem at3211757 : Packed 3211757 :=
  packed_of_table table3211757 (by decide +kernel) ⟨p10315383027023,p10315383027017,p10315383025399,p10315383024049,p10315383026827,p10315382882339,p10315382977667,p10315383016121,True.intro⟩ (by decide +kernel)

theorem span3211757 {m : ℕ} (lo : 3211757 ≤ m) (hi : m < 3211763) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211757
  · simpa only [same] using at3211757
  · exact False.elim (no_prime_in_gap (start:=3211758) (ds:=[2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211763 : List Entry := [⟨2,5,4,10315421568157⟩,⟨3,19,3,10315421563987⟩,⟨11,9,5,10315421568121⟩,⟨27,2,6,10315421568131⟩,⟨2,7,10,10315421565133⟩,⟨3,6,11,10315421560243⟩,⟨11,15,2,10315421567569⟩,⟨27,11,12,10315421547371⟩]
private theorem at3211763 : Packed 3211763 :=
  packed_of_table table3211763 (by decide +kernel) ⟨p10315421568157,p10315421563987,p10315421568121,p10315421568131,p10315421565133,p10315421560243,p10315421567569,p10315421547371,True.intro⟩ (by decide +kernel)

theorem span3211763 {m : ℕ} (lo : 3211763 ≤ m) (hi : m < 3211771) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211763
  · simpa only [same] using at3211763
  · exact False.elim (no_prime_in_gap (start:=3211764) (ds:=[2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3211771 : List Entry := [⟨2,7,8,10315472955989⟩,⟨3,3,5,10315472956417⟩,⟨11,8,6,10315472956367⟩,⟨27,10,9,10315472955257⟩,⟨2,16,7,10315472955287⟩,⟨3,21,10,10315472942473⟩,⟨11,15,11,10315472947921⟩,⟨27,19,3,10315472952283⟩]
private theorem at3211771 : Packed 3211771 :=
  packed_of_table table3211771 (by decide +kernel) ⟨p10315472955989,p10315472956417,p10315472956367,p10315472955257,p10315472955287,p10315472942473,p10315472947921,p10315472952283,True.intro⟩ (by decide +kernel)

theorem span3211771 {m : ℕ} (lo : 3211771 ≤ m) (hi : m < 3211777) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211771
  · simpa only [same] using at3211771
  · exact False.elim (no_prime_in_gap (start:=3211772) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3211777 : List Entry := [⟨2,4,2,10315511497727⟩,⟨3,3,4,10315511497721⟩,⟨11,7,6,10315511497663⟩,⟨27,15,7,10315511496977⟩,⟨2,2,8,10315511497289⟩,⟨3,6,5,10315511497699⟩,⟨11,10,9,10315511496529⟩,⟨27,22,3,10315511480041⟩]
private theorem at3211777 : Packed 3211777 :=
  packed_of_table table3211777 (by decide +kernel) ⟨p10315511497727,p10315511497721,p10315511497663,p10315511496977,p10315511497289,p10315511497699,p10315511496529,p10315511480041,True.intro⟩ (by decide +kernel)

theorem span3211777 {m : ℕ} (lo : 3211777 ≤ m) (hi : m < 3211811) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211777
  · simpa only [same] using at3211777
  · exact False.elim (no_prime_in_gap (start:=3211778) (ds:=[2,3,2,73,2,59,2,3,2,461,2,7,2,3,2,13,2,5,2,3,2,43,2,859,2,3,2,5,2,241,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211811 : List Entry := [⟨2,7,8,10315729899269⟩,⟨3,17,9,10315729896971⟩,⟨11,2,6,10315729899667⟩,⟨27,13,3,10315729899511⟩,⟨2,19,4,10315729895533⟩,⟨3,3,10,10315729896697⟩,⟨11,15,2,10315729899121⟩,⟨27,21,11,10315729880881⟩]
private theorem at3211811 : Packed 3211811 :=
  packed_of_table table3211811 (by decide +kernel) ⟨p10315729899269,p10315729896971,p10315729899667,p10315729899511,p10315729895533,p10315729896697,p10315729899121,p10315729880881,True.intro⟩ (by decide +kernel)

theorem span3211811 {m : ℕ} (lo : 3211811 ≤ m) (hi : m < 3211829) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211811
  · simpa only [same] using at3211811
  · exact False.elim (no_prime_in_gap (start:=3211812) (ds:=[2,11,2,3,2,7,2,13,2,3,2,227,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211829 : List Entry := [⟨2,8,7,10315845525053⟩,⟨3,21,11,10315845506377⟩,⟨11,18,5,10315845522643⟩,⟨27,2,9,10315845524111⟩,⟨2,13,4,10315845525001⟩,⟨3,22,12,10315845486797⟩,⟨11,20,6,10315845518423⟩,⟨27,19,3,10315845521083⟩]
private theorem at3211829 : Packed 3211829 :=
  packed_of_table table3211829 (by decide +kernel) ⟨p10315845525053,p10315845506377,p10315845522643,p10315845524111,p10315845525001,p10315845486797,p10315845518423,p10315845521083,True.intro⟩ (by decide +kernel)

theorem span3211829 {m : ℕ} (lo : 3211829 ≤ m) (hi : m < 3211841) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211829
  · simpa only [same] using at3211829
  · exact False.elim (no_prime_in_gap (start:=3211830) (ds:=[2,7,2,3,2,5,2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
