import AdjacentEightKernel
import Adj3200001X3220000P228
import Adj3200001X3220000P229

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3203999 : List Entry := [⟨2,14,4,10265609591617⟩,⟨3,17,3,10265609590403⟩,⟨11,12,5,10265609591843⟩,⟨27,5,9,10265609590867⟩,⟨2,26,2,10265609470609⟩,⟨3,23,6,10265609563283⟩,⟨11,9,8,10265609591537⟩,⟨27,8,12,10265609571271⟩]
private theorem at3203999 : Packed 3203999 :=
  packed_of_table table3203999 (by decide +kernel) ⟨p10265609591617,p10265609590403,p10265609591843,p10265609590867,p10265609470609,p10265609563283,p10265609591537,p10265609571271,True.intro⟩ (by decide +kernel)

theorem span3203999 {m : ℕ} (lo : 3203999 ≤ m) (hi : m < 3204011) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203999
  · simpa only [same] using at3203999
  · exact False.elim (no_prime_in_gap (start:=3204000) (ds:=[2,1619,2,3,2,5,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204011 : List Entry := [⟨2,4,7,10265686487951⟩,⟨3,13,3,10265686487887⟩,⟨11,15,10,10265686484497⟩,⟨27,11,9,10265686486903⟩,⟨2,5,8,10265686487677⟩,⟨3,17,6,10265686486463⟩,⟨11,9,11,10265686480177⟩,⟨27,18,2,10265686485563⟩]
private theorem at3204011 : Packed 3204011 :=
  packed_of_table table3204011 (by decide +kernel) ⟨p10265686487951,p10265686487887,p10265686484497,p10265686486903,p10265686487677,p10265686486463,p10265686480177,p10265686485563,True.intro⟩ (by decide +kernel)

theorem span3204011 {m : ℕ} (lo : 3204011 ≤ m) (hi : m < 3204013) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204011
  · simpa only [same] using at3204011
  · exact False.elim (no_prime_in_gap (start:=3204012) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3204013 : List Entry := [⟨2,4,5,10265699304143⟩,⟨3,9,10,10265699301113⟩,⟨11,24,11,10265699249891⟩,⟨27,21,7,10265699293081⟩,⟨2,11,8,10265699303641⟩,⟨3,18,13,10265699247299⟩,⟨11,16,15,10265698931093⟩,⟨27,22,3,10265699286481⟩]
private theorem at3204013 : Packed 3204013 :=
  packed_of_table table3204013 (by decide +kernel) ⟨p10265699304143,p10265699301113,p10265699249891,p10265699293081,p10265699303641,p10265699247299,p10265698931093,p10265699286481,True.intro⟩ (by decide +kernel)

theorem span3204013 {m : ℕ} (lo : 3204013 ≤ m) (hi : m < 3204029) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204013
  · simpa only [same] using at3204013
  · exact False.elim (no_prime_in_gap (start:=3204014) (ds:=[2,3,2,71,2,7,2,3,2,101,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204029 : List Entry := [⟨2,7,7,10265801832661⟩,⟨3,6,4,10265801832827⟩,⟨11,3,8,10265801832409⟩,⟨27,10,6,10265801832749⟩,⟨2,16,10,10265801828831⟩,⟨3,11,9,10265801831599⟩,⟨11,15,5,10265801832217⟩,⟨27,13,3,10265801832631⟩]
private theorem at3204029 : Packed 3204029 :=
  packed_of_table table3204029 (by decide +kernel) ⟨p10265801832661,p10265801832827,p10265801832409,p10265801832749,p10265801828831,p10265801831599,p10265801832217,p10265801832631,True.intro⟩ (by decide +kernel)

theorem span3204029 {m : ℕ} (lo : 3204029 ≤ m) (hi : m < 3204073) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204029
  · simpa only [same] using at3204029
  · exact False.elim (no_prime_in_gap (start:=3204030) (ds:=[2,479,2,3,2,5,2,47,2,3,2,17,2,73,2,3,2,7,2,83,2,3,2,1181,2,5,2,3,2,43,2,7,2,3,2,5,2,31,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3204073 : List Entry := [⟨2,7,4,10266083789309⟩,⟨3,11,6,10266083789179⟩,⟨11,24,5,10266083742947⟩,⟨27,13,3,10266083789119⟩,⟨2,17,2,10266083787733⟩,⟨3,3,11,10266083781409⟩,⟨11,26,15,10266083295847⟩,⟨27,6,8,10266083788907⟩]
private theorem at3204073 : Packed 3204073 :=
  packed_of_table table3204073 (by decide +kernel) ⟨p10266083789309,p10266083789179,p10266083742947,p10266083789119,p10266083787733,p10266083781409,p10266083295847,p10266083788907,True.intro⟩ (by decide +kernel)

theorem span3204073 {m : ℕ} (lo : 3204073 ≤ m) (hi : m < 3204101) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204073
  · simpa only [same] using at3204073
  · exact False.elim (no_prime_in_gap (start:=3204074) (ds:=[2,3,2,1303,2,499,2,3,2,127,2,5,2,3,2,7,2,11,2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204101 : List Entry := [⟨2,4,2,10266263218199⟩,⟨3,2,9,10266263217047⟩,⟨11,10,6,10266263218093⟩,⟨27,21,10,10266263204257⟩,⟨2,19,4,10266263214013⟩,⟨3,15,11,10266263209673⟩,⟨11,18,5,10266263215603⟩,⟨27,20,12,10266263190727⟩]
private theorem at3204101 : Packed 3204101 :=
  packed_of_table table3204101 (by decide +kernel) ⟨p10266263218199,p10266263217047,p10266263218093,p10266263204257,p10266263214013,p10266263209673,p10266263215603,p10266263190727,True.intro⟩ (by decide +kernel)

theorem span3204101 {m : ℕ} (lo : 3204101 ≤ m) (hi : m < 3204127) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204101
  · simpa only [same] using at3204101
  · exact False.elim (no_prime_in_gap (start:=3204102) (ds:=[2,7,2,3,2,23,2,17,2,3,2,11,2,5,2,3,2,1013,2,929,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3204127 : List Entry := [⟨2,11,4,10266429832033⟩,⟨3,10,6,10266429832013⟩,⟨11,15,2,10266429831529⟩,⟨27,13,3,10266429831919⟩,⟨2,7,10,10266429829093⟩,⟨3,14,9,10266429830599⟩,⟨11,22,12,10266429793693⟩,⟨27,9,11,10266429824201⟩]
private theorem at3204127 : Packed 3204127 :=
  packed_of_table table3204127 (by decide +kernel) ⟨p10266429832033,p10266429832013,p10266429831529,p10266429831919,p10266429829093,p10266429830599,p10266429793693,p10266429824201,True.intro⟩ (by decide +kernel)

theorem span3204127 {m : ℕ} (lo : 3204127 ≤ m) (hi : m < 3204137) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204127
  · simpa only [same] using at3204127
  · exact False.elim (no_prime_in_gap (start:=3204128) (ds:=[2,3,2,7,2,173,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204137 : List Entry := [⟨2,5,4,10266493914757⟩,⟨3,17,3,10266493913171⟩,⟨11,16,6,10266493913729⟩,⟨27,4,12,10266493894057⟩,⟨2,13,8,10266493914097⟩,⟨3,18,7,10266493912019⟩,⟨11,10,9,10266493913569⟩,⟨27,6,14,10266493772659⟩]
private theorem at3204137 : Packed 3204137 :=
  packed_of_table table3204137 (by decide +kernel) ⟨p10266493914757,p10266493913171,p10266493913729,p10266493894057,p10266493914097,p10266493912019,p10266493913569,p10266493772659,True.intro⟩ (by decide +kernel)

theorem span3204137 {m : ℕ} (lo : 3204137 ≤ m) (hi : m < 3204139) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204137
  · simpa only [same] using at3204137
  · exact False.elim (no_prime_in_gap (start:=3204138) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3204139 : List Entry := [⟨2,7,4,10266506731301⟩,⟨3,6,5,10266506731291⟩,⟨11,8,3,10266506731307⟩,⟨27,13,9,10266506729959⟩,⟨2,10,7,10266506731099⟩,⟨3,2,6,10266506731259⟩,⟨11,18,10,10266506725723⟩,⟨27,21,2,10266506720401⟩]
private theorem at3204139 : Packed 3204139 :=
  packed_of_table table3204139 (by decide +kernel) ⟨p10266506731301,p10266506731291,p10266506731307,p10266506729959,p10266506731099,p10266506731259,p10266506725723,p10266506720401,True.intro⟩ (by decide +kernel)

theorem span3204139 {m : ℕ} (lo : 3204139 ≤ m) (hi : m < 3204203) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204139
  · simpa only [same] using at3204139
  · exact False.elim (no_prime_in_gap (start:=3204140) (ds:=[2,3,2,17,2,5,2,3,2,13,2,613,2,3,2,5,2,11,2,3,2,79,2,37,2,3,2,691,2,349,2,3,2,7,2,5,2,3,2,11,2,29,2,3,2,5,2,7,2,3,2,31,2,389,2,3,2,881,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204203 : List Entry := [⟨2,2,7,10266916865041⟩,⟨3,5,6,10266916865143⟩,⟨11,16,3,10266916864229⟩,⟨27,12,4,10266916865083⟩,⟨2,11,8,10266916864681⟩,⟨3,18,5,10266916862603⟩,⟨11,7,9,10266916864051⟩,⟨27,21,2,10266916854289⟩]
private theorem at3204203 : Packed 3204203 :=
  packed_of_table table3204203 (by decide +kernel) ⟨p10266916865041,p10266916865143,p10266916864229,p10266916865083,p10266916864681,p10266916862603,p10266916864051,p10266916854289,True.intro⟩ (by decide +kernel)

theorem span3204203 {m : ℕ} (lo : 3204203 ≤ m) (hi : m < 3204209) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204203
  · simpa only [same] using at3204203
  · exact False.elim (no_prime_in_gap (start:=3204204) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
