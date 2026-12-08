import AdjacentEightKernel
import Adj3200001X3220000P301
import Adj3200001X3220000P302

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3217043 : List Entry := [⟨2,7,8,10349365663397⟩,⟨3,5,3,10349365663843⟩,⟨11,12,5,10349365663691⟩,⟨27,6,7,10349365663699⟩,⟨2,32,2,10349363485541⟩,⟨3,17,9,10349365661099⟩,⟨11,15,13,10349365608961⟩,⟨27,22,6,10349365646101⟩]
private theorem at3217043 : Packed 3217043 :=
  packed_of_table table3217043 (by decide +kernel) ⟨p10349365663397,p10349365663843,p10349365663691,p10349365663699,p10349363485541,p10349365661099,p10349365608961,p10349365646101,True.intro⟩ (by decide +kernel)

theorem span3217043 {m : ℕ} (lo : 3217043 ≤ m) (hi : m < 3217069) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217043
  · simpa only [same] using at3217043
  · exact False.elim (no_prime_in_gap (start:=3217044) (ds:=[2,5,2,3,2,11,2,1567,2,3,2,5,2,29,2,3,2,19,2,17,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3217069 : List Entry := [⟨2,8,2,10349532950741⟩,⟨3,3,5,10349532950737⟩,⟨11,12,7,10349532950459⟩,⟨27,5,6,10349532950719⟩,⟨2,10,4,10349532950699⟩,⟨3,11,3,10349532950671⟩,⟨11,9,11,10349532942817⟩,⟨27,7,9,10349532949619⟩]
private theorem at3217069 : Packed 3217069 :=
  packed_of_table table3217069 (by decide +kernel) ⟨p10349532950741,p10349532950737,p10349532950459,p10349532950719,p10349532950699,p10349532950671,p10349532942817,p10349532949619,True.intro⟩ (by decide +kernel)

theorem span3217069 {m : ℕ} (lo : 3217069 ≤ m) (hi : m < 3217073) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217069
  · simpa only [same] using at3217069
  · exact False.elim (no_prime_in_gap (start:=3217070) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217073 : List Entry := [⟨2,4,7,10349558687159⟩,⟨3,11,3,10349558687239⟩,⟨11,8,9,10349558686163⟩,⟨27,18,2,10349558684771⟩,⟨2,7,8,10349558686877⟩,⟨3,9,10,10349558684273⟩,⟨11,17,12,10349558665007⟩,⟨27,22,6,10349558669581⟩]
private theorem at3217073 : Packed 3217073 :=
  packed_of_table table3217073 (by decide +kernel) ⟨p10349558687159,p10349558687239,p10349558686163,p10349558684771,p10349558686877,p10349558684273,p10349558665007,p10349558669581,True.intro⟩ (by decide +kernel)

theorem span3217073 {m : ℕ} (lo : 3217073 ≤ m) (hi : m < 3217091) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217073
  · simpa only [same] using at3217073
  · exact False.elim (no_prime_in_gap (start:=3217074) (ds:=[2,5,2,3,2,23,2,7,2,3,2,5,2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217091 : List Entry := [⟨2,5,4,10349674502269⟩,⟨3,3,7,10349674502113⟩,⟨11,6,8,10349674501843⟩,⟨27,13,3,10349674502071⟩,⟨2,17,10,10349674497661⟩,⟨3,10,9,10349674501073⟩,⟨11,12,11,10349674494227⟩,⟨27,14,6,10349674501867⟩]
private theorem at3217091 : Packed 3217091 :=
  packed_of_table table3217091 (by decide +kernel) ⟨p10349674502269,p10349674502113,p10349674501843,p10349674502071,p10349674497661,p10349674501073,p10349674494227,p10349674501867,True.intro⟩ (by decide +kernel)

theorem span3217091 {m : ℕ} (lo : 3217091 ≤ m) (hi : m < 3217121) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217091
  · simpa only [same] using at3217091
  · exact False.elim (no_prime_in_gap (start:=3217092) (ds:=[2,11,2,3,2,13,2,19,2,3,2,47,2,5,2,3,2,7,2,1051,2,3,2,5,2,79,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217121 : List Entry := [⟨2,10,2,10349867528587⟩,⟨3,19,3,10349867524459⟩,⟨11,18,5,10349867526043⟩,⟨27,6,11,10349867520739⟩,⟨2,17,10,10349867524021⟩,⟨3,14,12,10349867507531⟩,⟨11,20,6,10349867521823⟩,⟨27,21,4,10349867517713⟩]
private theorem at3217121 : Packed 3217121 :=
  packed_of_table table3217121 (by decide +kernel) ⟨p10349867528587,p10349867524459,p10349867526043,p10349867520739,p10349867524021,p10349867507531,p10349867521823,p10349867517713,True.intro⟩ (by decide +kernel)

theorem span3217121 {m : ℕ} (lo : 3217121 ≤ m) (hi : m < 3217133) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217121
  · simpa only [same] using at3217121
  · exact False.elim (no_prime_in_gap (start:=3217122) (ds:=[2,7,2,3,2,929,2,907,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217133 : List Entry := [⟨2,4,5,10349944739663⟩,⟨3,10,3,10349944739633⟩,⟨11,15,7,10349944738921⟩,⟨27,12,8,10349944739131⟩,⟨2,11,4,10349944739593⟩,⟨3,2,6,10349944739627⟩,⟨11,7,9,10349944738531⟩,⟨27,9,10,10349944736657⟩]
private theorem at3217133 : Packed 3217133 :=
  packed_of_table table3217133 (by decide +kernel) ⟨p10349944739663,p10349944739633,p10349944738921,p10349944739131,p10349944739593,p10349944739627,p10349944738531,p10349944736657,True.intro⟩ (by decide +kernel)

theorem span3217133 {m : ℕ} (lo : 3217133 ≤ m) (hi : m < 3217141) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217133
  · simpa only [same] using at3217133
  · exact False.elim (no_prime_in_gap (start:=3217134) (ds:=[2,5,2,3,2,67,2]) (by decide +kernel) (by omega) hi prime)

private def table3217141 : List Entry := [⟨2,7,4,10349996213861⟩,⟨3,11,6,10349996213731⟩,⟨11,9,5,10349996213833⟩,⟨27,5,9,10349996212747⟩,⟨2,8,10,10349996210837⟩,⟨3,13,3,10349996213647⟩,⟨11,6,8,10349996213443⟩,⟨27,18,2,10349996211323⟩]
private theorem at3217141 : Packed 3217141 :=
  packed_of_table table3217141 (by decide +kernel) ⟨p10349996213861,p10349996213731,p10349996213833,p10349996212747,p10349996210837,p10349996213647,p10349996213443,p10349996211323,True.intro⟩ (by decide +kernel)

theorem span3217141 {m : ℕ} (lo : 3217141 ≤ m) (hi : m < 3217157) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217141
  · simpa only [same] using at3217141
  · exact False.elim (no_prime_in_gap (start:=3217142) (ds:=[2,3,2,5,2,41,2,3,2,7,2,53,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217157 : List Entry := [⟨2,10,7,10350099162427⟩,⟨3,15,11,10350099154121⟩,⟨11,2,12,10350099141923⟩,⟨27,13,9,10350099161287⟩,⟨2,19,4,10350099158461⟩,⟨3,21,5,10350099151681⟩,⟨11,24,13,10350099062003⟩,⟨27,22,6,10350099144901⟩]
private theorem at3217157 : Packed 3217157 :=
  packed_of_table table3217157 (by decide +kernel) ⟨p10350099162427,p10350099154121,p10350099141923,p10350099161287,p10350099158461,p10350099151681,p10350099062003,p10350099144901,True.intro⟩ (by decide +kernel)

theorem span3217157 {m : ℕ} (lo : 3217157 ≤ m) (hi : m < 3217177) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217157
  · simpa only [same] using at3217157
  · exact False.elim (no_prime_in_gap (start:=3217158) (ds:=[2,11,2,3,2,83,2,5,2,3,2,107,2,23,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3217177 : List Entry := [⟨2,4,2,10350227849327⟩,⟨3,2,6,10350227849267⟩,⟨11,7,9,10350227848171⟩,⟨27,11,3,10350227849263⟩,⟨2,10,5,10350227849251⟩,⟨3,12,8,10350227848747⟩,⟨11,15,11,10350227840809⟩,⟨27,9,7,10350227849153⟩]
private theorem at3217177 : Packed 3217177 :=
  packed_of_table table3217177 (by decide +kernel) ⟨p10350227849327,p10350227849267,p10350227848171,p10350227849263,p10350227849251,p10350227848747,p10350227840809,p10350227849153,True.intro⟩ (by decide +kernel)

theorem span3217177 {m : ℕ} (lo : 3217177 ≤ m) (hi : m < 3217189) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217177
  · simpa only [same] using at3217177
  · exact False.elim (no_prime_in_gap (start:=3217178) (ds:=[2,3,2,11,2,73,2,3,2,37,2]) (by decide +kernel) (by omega) hi prime)

private def table3217189 : List Entry := [⟨2,13,8,10350305061049⟩,⟨3,3,4,10350305061713⟩,⟨11,12,7,10350305061419⟩,⟨27,2,6,10350305061683⟩,⟨2,17,5,10350305060101⟩,⟨3,11,3,10350305061631⟩,⟨11,4,9,10350305060573⟩,⟨27,15,2,10350305061137⟩]
private theorem at3217189 : Packed 3217189 :=
  packed_of_table table3217189 (by decide +kernel) ⟨p10350305061049,p10350305061713,p10350305061419,p10350305061683,p10350305060101,p10350305061631,p10350305060573,p10350305061137,True.intro⟩ (by decide +kernel)

theorem span3217189 {m : ℕ} (lo : 3217189 ≤ m) (hi : m < 3217219) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217189
  · simpa only [same] using at3217189
  · exact False.elim (no_prime_in_gap (start:=3217190) (ds:=[2,3,2,7,2,5,2,3,2,17,2,13,2,3,2,5,2,7,2,3,2,31,2,19,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
