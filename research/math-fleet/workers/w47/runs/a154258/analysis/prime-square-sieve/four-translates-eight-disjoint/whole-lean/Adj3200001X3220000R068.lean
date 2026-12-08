import AdjacentEightKernel
import Adj3200001X3220000P260
import Adj3200001X3220000P261

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3209891 : List Entry := [⟨2,2,5,10303400231857⟩,⟨3,6,4,10303400231867⟩,⟨11,4,9,10303400230733⟩,⟨27,19,3,10303400227723⟩,⟨2,7,7,10303400231701⟩,⟨3,13,6,10303400231587⟩,⟨11,15,10,10303400228257⟩,⟨27,8,12,10303400211151⟩]
private theorem at3209891 : Packed 3209891 :=
  packed_of_table table3209891 (by decide +kernel) ⟨p10303400231857,p10303400231867,p10303400230733,p10303400227723,p10303400231701,p10303400231587,p10303400228257,p10303400211151,True.intro⟩ (by decide +kernel)

theorem span3209891 {m : ℕ} (lo : 3209891 ≤ m) (hi : m < 3209929) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209891
  · simpa only [same] using at3209891
  · exact False.elim (no_prime_in_gap (start:=3209892) (ds:=[2,107,2,3,2,631,2,7,2,3,2,23,2,5,2,3,2,593,2,1087,2,3,2,5,2,19,2,3,2,11,2,17,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3209929 : List Entry := [⟨2,7,7,10303644184861⟩,⟨3,13,3,10303644184807⟩,⟨11,12,2,10303644184907⟩,⟨27,15,10,10303644181433⟩,⟨2,11,8,10303644184513⟩,⟨3,17,9,10303644182291⟩,⟨11,18,11,10303644174547⟩,⟨27,21,5,10303644174097⟩]
private theorem at3209929 : Packed 3209929 :=
  packed_of_table table3209929 (by decide +kernel) ⟨p10303644184861,p10303644184807,p10303644184907,p10303644181433,p10303644184513,p10303644182291,p10303644174547,p10303644174097,True.intro⟩ (by decide +kernel)

theorem span3209929 {m : ℕ} (lo : 3209929 ≤ m) (hi : m < 3209933) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209929
  · simpa only [same] using at3209929
  · exact False.elim (no_prime_in_gap (start:=3209930) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209933 : List Entry := [⟨2,10,4,10303669864427⟩,⟨3,6,5,10303669864459⟩,⟨11,17,6,10303669862839⟩,⟨27,3,8,10303669864073⟩,⟨2,16,2,10303669863503⟩,⟨3,11,9,10303669863247⟩,⟨11,12,13,10303669810067⟩,⟨27,15,10,10303669860881⟩]
private theorem at3209933 : Packed 3209933 :=
  packed_of_table table3209933 (by decide +kernel) ⟨p10303669864427,p10303669864459,p10303669862839,p10303669864073,p10303669863503,p10303669863247,p10303669810067,p10303669860881,True.intro⟩ (by decide +kernel)

theorem span3209933 {m : ℕ} (lo : 3209933 ≤ m) (hi : m < 3209939) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209933
  · simpa only [same] using at3209933
  · exact False.elim (no_prime_in_gap (start:=3209934) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209939 : List Entry := [⟨2,10,4,10303708383659⟩,⟨3,13,3,10303708383487⟩,⟨11,3,8,10303708383289⟩,⟨27,20,12,10303708356247⟩,⟨2,16,13,10303708328447⟩,⟨3,21,11,10303708364857⟩,⟨11,15,7,10303708382953⟩,⟨27,27,16,10303707213161⟩]
private theorem at3209939 : Packed 3209939 :=
  packed_of_table table3209939 (by decide +kernel) ⟨p10303708383659,p10303708383487,p10303708383289,p10303708356247,p10303708328447,p10303708364857,p10303708382953,p10303707213161,True.intro⟩ (by decide +kernel)

theorem span3209939 {m : ℕ} (lo : 3209939 ≤ m) (hi : m < 3209951) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209939
  · simpa only [same] using at3209939
  · exact False.elim (no_prime_in_gap (start:=3209940) (ds:=[2,7,2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209951 : List Entry := [⟨2,7,8,10303785421949⟩,⟨3,11,6,10303785422251⟩,⟨11,18,5,10303785419803⟩,⟨27,13,3,10303785422191⟩,⟨2,17,10,10303785417781⟩,⟨3,14,15,10303785049927⟩,⟨11,9,13,10303785368089⟩,⟨27,21,7,10303785411313⟩]
private theorem at3209951 : Packed 3209951 :=
  packed_of_table table3209951 (by decide +kernel) ⟨p10303785421949,p10303785422251,p10303785419803,p10303785422191,p10303785417781,p10303785049927,p10303785368089,p10303785411313,True.intro⟩ (by decide +kernel)

theorem span3209951 {m : ℕ} (lo : 3209951 ≤ m) (hi : m < 3209953) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209951
  · simpa only [same] using at3209951
  · exact False.elim (no_prime_in_gap (start:=3209952) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3209953 : List Entry := [⟨2,4,2,10303798262207⟩,⟨3,3,7,10303798262041⟩,⟨11,17,6,10303798260559⟩,⟨27,14,9,10303798260703⟩,⟨2,7,4,10303798262189⟩,⟨3,15,5,10303798261577⟩,⟨11,21,8,10303798250833⟩,⟨27,18,11,10303798251731⟩]
private theorem at3209953 : Packed 3209953 :=
  packed_of_table table3209953 (by decide +kernel) ⟨p10303798262207,p10303798262041,p10303798260559,p10303798260703,p10303798262189,p10303798261577,p10303798250833,p10303798251731,True.intro⟩ (by decide +kernel)

theorem span3209953 {m : ℕ} (lo : 3209953 ≤ m) (hi : m < 3209971) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209953
  · simpa only [same] using at3209953
  · exact False.elim (no_prime_in_gap (start:=3209954) (ds:=[2,3,2,17,2,47,2,3,2,89,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3209971 : List Entry := [⟨2,5,4,10303913820829⟩,⟨3,11,3,10303913820751⟩,⟨11,23,6,10303913792131⟩,⟨27,6,7,10303913820691⟩,⟨2,10,5,10303913820763⟩,⟨3,21,2,10303913809897⟩,⟨11,24,11,10303913766563⟩,⟨27,9,10,10303913817809⟩]
private theorem at3209971 : Packed 3209971 :=
  packed_of_table table3209971 (by decide +kernel) ⟨p10303913820829,p10303913820751,p10303913792131,p10303913820691,p10303913820763,p10303913809897,p10303913766563,p10303913817809,True.intro⟩ (by decide +kernel)

theorem span3209971 {m : ℕ} (lo : 3209971 ≤ m) (hi : m < 3210001) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209971
  · simpa only [same] using at3209971
  · exact False.elim (no_prime_in_gap (start:=3209972) (ds:=[2,3,2,5,2,269,2,3,2,29,2,7,2,3,2,11,2,659,2,3,2,19,2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3210001 : List Entry := [⟨2,20,5,10304106413213⟩,⟨3,3,4,10304106419993⟩,⟨11,9,7,10304106419809⟩,⟨27,7,6,10304106419951⟩,⟨2,2,13,10304106365713⟩,⟨3,14,9,10304106418471⟩,⟨11,15,2,10304106419401⟩,⟨27,13,3,10304106419791⟩]
private theorem at3210001 : Packed 3210001 :=
  packed_of_table table3210001 (by decide +kernel) ⟨p10304106413213,p10304106419993,p10304106419809,p10304106419951,p10304106365713,p10304106418471,p10304106419401,p10304106419791,True.intro⟩ (by decide +kernel)

theorem span3210001 {m : ℕ} (lo : 3210001 ≤ m) (hi : m < 3210017) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210001
  · simpa only [same] using at3210001
  · exact False.elim (no_prime_in_gap (start:=3210002) (ds:=[2,3,2,5,2,79,2,3,2,7,2,41,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210017 : List Entry := [⟨2,4,5,10304209140263⟩,⟨3,10,3,10304209140233⟩,⟨11,7,9,10304209139131⟩,⟨27,13,6,10304209140019⟩,⟨2,17,2,10304209138693⟩,⟨3,12,4,10304209140139⟩,⟨11,9,10,10304209137241⟩,⟨27,21,8,10304209128929⟩]
private theorem at3210017 : Packed 3210017 :=
  packed_of_table table3210017 (by decide +kernel) ⟨p10304209140263,p10304209140233,p10304209139131,p10304209140019,p10304209138693,p10304209140139,p10304209137241,p10304209128929,True.intro⟩ (by decide +kernel)

theorem span3210017 {m : ℕ} (lo : 3210017 ≤ m) (hi : m < 3210023) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210017
  · simpa only [same] using at3210017
  · exact False.elim (no_prime_in_gap (start:=3210018) (ds:=[2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210023 : List Entry := [⟨2,17,8,10304247658493⟩,⟨3,11,3,10304247660439⟩,⟨11,9,7,10304247660337⟩,⟨27,15,5,10304247659921⟩,⟨2,25,10,10304247582481⟩,⟨3,12,4,10304247660379⟩,⟨11,28,9,10304247341573⟩,⟨27,6,11,10304247652627⟩]
private theorem at3210023 : Packed 3210023 :=
  packed_of_table table3210023 (by decide +kernel) ⟨p10304247658493,p10304247660439,p10304247660337,p10304247659921,p10304247582481,p10304247660379,p10304247341573,p10304247652627,True.intro⟩ (by decide +kernel)

theorem span3210023 {m : ℕ} (lo : 3210023 ≤ m) (hi : m < 3210043) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210023
  · simpa only [same] using at3210023
  · exact False.elim (no_prime_in_gap (start:=3210024) (ds:=[2,5,2,3,2,73,2,11,2,3,2,5,2,67,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
