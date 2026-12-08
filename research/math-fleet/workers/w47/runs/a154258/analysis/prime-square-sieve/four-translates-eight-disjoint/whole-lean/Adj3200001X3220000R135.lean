import AdjacentEightKernel
import Adj3200001X3220000P316
import Adj3200001X3220000P317

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3219863 : List Entry := [⟨2,17,10,10367517734149⟩,⟨3,5,6,10367517738703⟩,⟨11,16,3,10367517737789⟩,⟨27,13,9,10367517737407⟩,⟨2,7,11,10367517730837⟩,⟨3,9,7,10367517738569⟩,⟨11,18,5,10367517736171⟩,⟨27,21,2,10367517727849⟩]
private theorem at3219863 : Packed 3219863 :=
  packed_of_table table3219863 (by decide +kernel) ⟨p10367517734149,p10367517738703,p10367517737789,p10367517737407,p10367517730837,p10367517738569,p10367517736171,p10367517727849,True.intro⟩ (by decide +kernel)

theorem span3219863 {m : ℕ} (lo : 3219863 ≤ m) (hi : m < 3219889) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219863
  · simpa only [same] using at3219863
  · exact False.elim (no_prime_in_gap (start:=3219864) (ds:=[2,5,2,3,2,571,2,359,2,3,2,5,2,31,2,3,2,7,2,43,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3219889 : List Entry := [⟨2,2,5,10367685172297⟩,⟨3,17,6,10367685170663⟩,⟨11,9,7,10367685172129⟩,⟨27,5,9,10367685171187⟩,⟨2,10,2,10367685172267⟩,⟨3,3,11,10367685164401⟩,⟨11,18,8,10367685169307⟩,⟨27,15,10,10367685168713⟩]
private theorem at3219889 : Packed 3219889 :=
  packed_of_table table3219889 (by decide +kernel) ⟨p10367685172297,p10367685170663,p10367685172129,p10367685171187,p10367685172267,p10367685164401,p10367685169307,p10367685168713,True.intro⟩ (by decide +kernel)

theorem span3219889 {m : ℕ} (lo : 3219889 ≤ m) (hi : m < 3219893) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219889
  · simpa only [same] using at3219889
  · exact False.elim (no_prime_in_gap (start:=3219890) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219893 : List Entry := [⟨2,7,7,10367710931269⟩,⟨3,9,5,10367710931393⟩,⟨11,10,3,10367710931401⟩,⟨27,3,11,10367710923553⟩,⟨2,16,2,10367710930463⟩,⟨3,21,14,10367710778377⟩,⟨11,20,6,10367710924631⟩,⟨27,13,12,10367710910507⟩]
private theorem at3219893 : Packed 3219893 :=
  packed_of_table table3219893 (by decide +kernel) ⟨p10367710931269,p10367710931393,p10367710931401,p10367710923553,p10367710930463,p10367710778377,p10367710924631,p10367710910507,True.intro⟩ (by decide +kernel)

theorem span3219893 {m : ℕ} (lo : 3219893 ≤ m) (hi : m < 3219901) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219893
  · simpa only [same] using at3219893
  · exact False.elim (no_prime_in_gap (start:=3219894) (ds:=[2,5,2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private def table3219901 : List Entry := [⟨2,4,13,10367762395511⟩,⟨3,6,5,10367762449771⟩,⟨11,10,3,10367762449753⟩,⟨27,2,6,10367762449763⟩,⟨2,25,2,10367762374777⟩,⟨3,12,4,10367762449651⟩,⟨11,9,7,10367762449609⟩,⟨27,11,9,10367762448583⟩]
private theorem at3219901 : Packed 3219901 :=
  packed_of_table table3219901 (by decide +kernel) ⟨p10367762395511,p10367762449771,p10367762449753,p10367762449763,p10367762374777,p10367762449651,p10367762449609,p10367762448583,True.intro⟩ (by decide +kernel)

theorem span3219901 {m : ℕ} (lo : 3219901 ≤ m) (hi : m < 3219917) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219901
  · simpa only [same] using at3219901
  · exact False.elim (no_prime_in_gap (start:=3219902) (ds:=[2,3,2,5,2,1193,2,3,2,19,2,157,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219917 : List Entry := [⟨2,11,4,10367865486793⟩,⟨3,15,5,10367865486257⟩,⟨11,10,9,10367865485689⟩,⟨27,13,6,10367865486619⟩,⟨2,17,10,10367865482269⟩,⟨3,16,12,10367865465169⟩,⟨11,24,11,10367865432611⟩,⟨27,18,2,10367865484331⟩]
private theorem at3219917 : Packed 3219917 :=
  packed_of_table table3219917 (by decide +kernel) ⟨p10367865486793,p10367865486257,p10367865485689,p10367865486619,p10367865482269,p10367865465169,p10367865432611,p10367865484331,True.intro⟩ (by decide +kernel)

theorem span3219917 {m : ℕ} (lo : 3219917 ≤ m) (hi : m < 3219929) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219917
  · simpa only [same] using at3219917
  · exact False.elim (no_prime_in_gap (start:=3219918) (ds:=[2,17,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219929 : List Entry := [⟨2,10,7,10367942764819⟩,⟨3,5,9,10367942763883⟩,⟨11,16,3,10367942764061⟩,⟨27,21,10,10367942751097⟩,⟨2,14,4,10367942764657⟩,⟨3,8,12,10367942744287⟩,⟨11,25,6,10367942689963⟩,⟨27,3,14,10367942622937⟩]
private theorem at3219929 : Packed 3219929 :=
  packed_of_table table3219929 (by decide +kernel) ⟨p10367942764819,p10367942763883,p10367942764061,p10367942751097,p10367942764657,p10367942744287,p10367942689963,p10367942622937,True.intro⟩ (by decide +kernel)

theorem span3219929 {m : ℕ} (lo : 3219929 ≤ m) (hi : m < 3219947) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219929
  · simpa only [same] using at3219929
  · exact False.elim (no_prime_in_gap (start:=3219930) (ds:=[2,11,2,3,2,5,2,7,2,3,2,1511,2,653,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219947 : List Entry := [⟨2,10,7,10368058682587⟩,⟨3,9,5,10368058682753⟩,⟨11,15,8,10368058681769⟩,⟨27,7,6,10368058682759⟩,⟨2,17,2,10368058681213⟩,⟨3,16,12,10368058661089⟩,⟨11,18,10,10368058677211⟩,⟨27,24,4,10368058636459⟩]
private theorem at3219947 : Packed 3219947 :=
  packed_of_table table3219947 (by decide +kernel) ⟨p10368058682587,p10368058682753,p10368058681769,p10368058682759,p10368058681213,p10368058661089,p10368058677211,p10368058636459,True.intro⟩ (by decide +kernel)

theorem span3219947 {m : ℕ} (lo : 3219947 ≤ m) (hi : m < 3219959) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219947
  · simpa only [same] using at3219947
  · exact False.elim (no_prime_in_gap (start:=3219948) (ds:=[2,19,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219959 : List Entry := [⟨2,8,7,10368135961493⟩,⟨3,23,6,10368135932963⟩,⟨11,12,5,10368135961523⟩,⟨27,14,3,10368135961327⟩,⟨2,20,11,10368135946997⟩,⟨3,9,13,10368135907361⟩,⟨11,15,8,10368135960641⟩,⟨27,18,2,10368135959123⟩]
private theorem at3219959 : Packed 3219959 :=
  packed_of_table table3219959 (by decide +kernel) ⟨p10368135961493,p10368135932963,p10368135961523,p10368135961327,p10368135946997,p10368135907361,p10368135960641,p10368135959123,True.intro⟩ (by decide +kernel)

theorem span3219959 {m : ℕ} (lo : 3219959 ≤ m) (hi : m < 3219967) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219959
  · simpa only [same] using at3219959
  · exact False.elim (no_prime_in_gap (start:=3219960) (ds:=[2,79,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3219967 : List Entry := [⟨2,4,7,10368187480919⟩,⟨3,5,3,10368187481083⟩,⟨11,7,6,10368187481023⟩,⟨27,12,8,10368187480531⟩,⟨2,10,13,10368187426747⟩,⟨3,6,5,10368187481059⟩,⟨11,2,9,10368187479943⟩,⟨27,9,10,10368187478057⟩]
private theorem at3219967 : Packed 3219967 :=
  packed_of_table table3219967 (by decide +kernel) ⟨p10368187480919,p10368187481083,p10368187481023,p10368187480531,p10368187426747,p10368187481059,p10368187479943,p10368187478057,True.intro⟩ (by decide +kernel)

theorem span3219967 {m : ℕ} (lo : 3219967 ≤ m) (hi : m < 3219973) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219967
  · simpa only [same] using at3219967
  · exact False.elim (no_prime_in_gap (start:=3219968) (ds:=[2,3,2,569,2]) (by decide +kernel) (by omega) hi prime)

private def table3219973 : List Entry := [⟨2,5,4,10368226120717⟩,⟨3,3,8,10368226120289⟩,⟨11,15,2,10368226120129⟩,⟨27,19,6,10368226116511⟩,⟨2,16,10,10368226116719⟩,⟨3,17,3,10368226119131⟩,⟨11,10,12,10368226099949⟩,⟨27,21,7,10368226109641⟩]
private theorem at3219973 : Packed 3219973 :=
  packed_of_table table3219973 (by decide +kernel) ⟨p10368226120717,p10368226120289,p10368226120129,p10368226116511,p10368226116719,p10368226119131,p10368226099949,p10368226109641,True.intro⟩ (by decide +kernel)

theorem span3219973 {m : ℕ} (lo : 3219973 ≤ m) (hi : m < 3219989) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219973
  · simpa only [same] using at3219973
  · exact False.elim (no_prime_in_gap (start:=3219974) (ds:=[2,3,2,23,2,7,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
