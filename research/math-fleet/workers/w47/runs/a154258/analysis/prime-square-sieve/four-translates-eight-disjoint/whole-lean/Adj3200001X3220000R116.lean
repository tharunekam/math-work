import AdjacentEightKernel
import Adj3200001X3220000P300
import Adj3200001X3220000P301

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3216931 : List Entry := [⟨2,10,7,10348645058539⟩,⟨3,11,6,10348645058611⟩,⟨11,18,5,10348645056163⟩,⟨27,13,3,10348645058551⟩,⟨2,20,13,10348644997709⟩,⟨3,12,8,10348645058179⟩,⟨11,9,10,10348645055713⟩,⟨27,15,2,10348645058177⟩]
private theorem at3216931 : Packed 3216931 :=
  packed_of_table table3216931 (by decide +kernel) ⟨p10348645058539,p10348645058611,p10348645056163,p10348645058551,p10348644997709,p10348645058179,p10348645055713,p10348645058177,True.intro⟩ (by decide +kernel)

theorem span3216931 {m : ℕ} (lo : 3216931 ≤ m) (hi : m < 3216937) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216931
  · simpa only [same] using at3216931
  · exact False.elim (no_prime_in_gap (start:=3216932) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3216937 : List Entry := [⟨2,7,4,10348683661949⟩,⟨3,5,3,10348683661963⟩,⟨11,15,8,10348683660929⟩,⟨27,2,9,10348683660839⟩,⟨2,10,7,10348683661747⟩,⟨3,9,10,10348683658913⟩,⟨11,17,6,10348683660319⟩,⟨27,18,2,10348683659411⟩]
private theorem at3216937 : Packed 3216937 :=
  packed_of_table table3216937 (by decide +kernel) ⟨p10348683661949,p10348683661963,p10348683660929,p10348683660839,p10348683661747,p10348683658913,p10348683660319,p10348683659411,True.intro⟩ (by decide +kernel)

theorem span3216937 {m : ℕ} (lo : 3216937 ≤ m) (hi : m < 3216949) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216937
  · simpa only [same] using at3216937
  · exact False.elim (no_prime_in_gap (start:=3216938) (ds:=[2,3,2,7,2,619,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3216949 : List Entry := [⟨2,4,2,10348760868599⟩,⟨3,7,6,10348760868527⟩,⟨11,10,3,10348760868553⟩,⟨27,15,7,10348760867849⟩,⟨2,13,4,10348760868361⟩,⟨3,19,9,10348760863267⟩,⟨11,12,5,10348760868443⟩,⟨27,6,11,10348760860699⟩]
private theorem at3216949 : Packed 3216949 :=
  packed_of_table table3216949 (by decide +kernel) ⟨p10348760868599,p10348760868527,p10348760868553,p10348760867849,p10348760868361,p10348760863267,p10348760868443,p10348760860699,True.intro⟩ (by decide +kernel)

theorem span3216949 {m : ℕ} (lo : 3216949 ≤ m) (hi : m < 3216977) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216949
  · simpa only [same] using at3216949
  · exact False.elim (no_prime_in_gap (start:=3216950) (ds:=[2,3,2,1619,2,5,2,3,2,43,2,11,2,3,2,5,2,13,2,3,2,269,2,523,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216977 : List Entry := [⟨2,4,2,10348941018527⟩,⟨3,10,6,10348941018413⟩,⟨11,9,4,10348941018497⟩,⟨27,13,3,10348941018319⟩,⟨2,7,8,10348941018077⟩,⟨3,18,11,10348941008027⟩,⟨11,12,5,10348941018371⟩,⟨27,15,7,10348941017777⟩]
private theorem at3216977 : Packed 3216977 :=
  packed_of_table table3216977 (by decide +kernel) ⟨p10348941018527,p10348941018413,p10348941018497,p10348941018319,p10348941018077,p10348941008027,p10348941018371,p10348941017777,True.intro⟩ (by decide +kernel)

theorem span3216977 {m : ℕ} (lo : 3216977 ≤ m) (hi : m < 3216979) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216977
  · simpa only [same] using at3216977
  · exact False.elim (no_prime_in_gap (start:=3216978) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3216979 : List Entry := [⟨2,7,4,10348953886421⟩,⟨3,6,7,10348953886267⟩,⟨11,15,5,10348953885817⟩,⟨27,2,9,10348953885311⟩,⟨2,23,10,10348953854761⟩,⟨3,17,6,10348953884783⟩,⟨11,18,2,10348953883867⟩,⟨27,9,11,10348953878513⟩]
private theorem at3216979 : Packed 3216979 :=
  packed_of_table table3216979 (by decide +kernel) ⟨p10348953886421,p10348953886267,p10348953885817,p10348953885311,p10348953854761,p10348953884783,p10348953883867,p10348953878513,True.intro⟩ (by decide +kernel)

theorem span3216979 {m : ℕ} (lo : 3216979 ≤ m) (hi : m < 3216991) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216979
  · simpa only [same] using at3216979
  · exact False.elim (no_prime_in_gap (start:=3216980) (ds:=[2,3,2,7,2,5,2,3,2,331,2]) (by decide +kernel) (by omega) hi prime)

private def table3216991 : List Entry := [⟨2,8,5,10349031094037⟩,⟨3,6,4,10349031094067⟩,⟨11,10,3,10349031094033⟩,⟨27,2,6,10349031094043⟩,⟨2,16,10,10349031090071⟩,⟨3,22,15,10349030704273⟩,⟨11,9,7,10349031093889⟩,⟨27,20,12,10349031066607⟩]
private theorem at3216991 : Packed 3216991 :=
  packed_of_table table3216991 (by decide +kernel) ⟨p10349031094037,p10349031094067,p10349031094033,p10349031094043,p10349031090071,p10349030704273,p10349031093889,p10349031066607,True.intro⟩ (by decide +kernel)

theorem span3216991 {m : ℕ} (lo : 3216991 ≤ m) (hi : m < 3217001) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216991
  · simpa only [same] using at3216991
  · exact False.elim (no_prime_in_gap (start:=3216992) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217001 : List Entry := [⟨2,7,4,10349095433981⟩,⟨3,9,7,10349095433801⟩,⟨11,12,2,10349095433867⟩,⟨27,14,3,10349095433647⟩,⟨2,11,8,10349095433473⟩,⟨3,17,6,10349095432343⟩,⟨11,15,5,10349095433377⟩,⟨27,10,9,10349095432817⟩]
private theorem at3217001 : Packed 3217001 :=
  packed_of_table table3217001 (by decide +kernel) ⟨p10349095433981,p10349095433801,p10349095433867,p10349095433647,p10349095433473,p10349095432343,p10349095433377,p10349095432817,True.intro⟩ (by decide +kernel)

theorem span3217001 {m : ℕ} (lo : 3217001 ≤ m) (hi : m < 3217003) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217001
  · simpa only [same] using at3217001
  · exact False.elim (no_prime_in_gap (start:=3217002) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3217003 : List Entry := [⟨2,2,7,10349108301841⟩,⟨3,5,3,10349108302003⟩,⟨11,4,6,10349108301953⟩,⟨27,18,2,10349108299451⟩,⟨2,16,11,10349108293103⟩,⟨3,6,10,10349108298979⟩,⟨11,15,8,10349108300969⟩,⟨27,27,14,10349107963489⟩]
private theorem at3217003 : Packed 3217003 :=
  packed_of_table table3217003 (by decide +kernel) ⟨p10349108301841,p10349108302003,p10349108301953,p10349108299451,p10349108293103,p10349108298979,p10349108300969,p10349107963489,True.intro⟩ (by decide +kernel)

theorem span3217003 {m : ℕ} (lo : 3217003 ≤ m) (hi : m < 3217007) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217003
  · simpa only [same] using at3217003
  · exact False.elim (no_prime_in_gap (start:=3217004) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217007 : List Entry := [⟨2,13,8,10349134037377⟩,⟨3,11,6,10349134037899⟩,⟨11,16,3,10349134037069⟩,⟨27,9,7,10349134037873⟩,⟨2,4,11,10349134030127⟩,⟨3,3,13,10349133983761⟩,⟨11,2,9,10349134036903⟩,⟨27,6,10,10349134035043⟩]
private theorem at3217007 : Packed 3217007 :=
  packed_of_table table3217007 (by decide +kernel) ⟨p10349134037377,p10349134037899,p10349134037069,p10349134037873,p10349134030127,p10349133983761,p10349134036903,p10349134035043,True.intro⟩ (by decide +kernel)

theorem span3217007 {m : ℕ} (lo : 3217007 ≤ m) (hi : m < 3217021) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217007
  · simpa only [same] using at3217007
  · exact False.elim (no_prime_in_gap (start:=3217008) (ds:=[2,47,2,3,2,191,2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3217021 : List Entry := [⟨2,2,4,10349224114433⟩,⟨3,7,6,10349224114367⟩,⟨11,16,3,10349224113461⟩,⟨27,10,9,10349224113257⟩,⟨2,13,8,10349224113769⟩,⟨3,6,7,10349224114267⟩,⟨11,18,2,10349224111867⟩,⟨27,9,11,10349224106513⟩]
private theorem at3217021 : Packed 3217021 :=
  packed_of_table table3217021 (by decide +kernel) ⟨p10349224114433,p10349224114367,p10349224113461,p10349224113257,p10349224113769,p10349224114267,p10349224111867,p10349224106513,True.intro⟩ (by decide +kernel)

theorem span3217021 {m : ℕ} (lo : 3217021 ≤ m) (hi : m < 3217043) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217021
  · simpa only [same] using at3217021
  · exact False.elim (no_prime_in_gap (start:=3217022) (ds:=[2,3,2,5,2,11,2,3,2,233,2,23,2,3,2,73,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
