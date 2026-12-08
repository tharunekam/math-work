import AdjacentEightKernel
import Adj3200001X3220000P237
import Adj3200001X3220000P238

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3205897 : List Entry := [⟨2,10,7,10277775574387⟩,⟨3,6,5,10277775574579⟩,⟨11,7,6,10277775574543⟩,⟨27,3,8,10277775574193⟩,⟨2,13,4,10277775574369⟩,⟨3,11,3,10277775574519⟩,⟨11,15,2,10277775574009⟩,⟨27,2,9,10277775573479⟩]
private theorem at3205897 : Packed 3205897 :=
  packed_of_table table3205897 (by decide +kernel) ⟨p10277775574387,p10277775574579,p10277775574543,p10277775574193,p10277775574369,p10277775574519,p10277775574009,p10277775573479,True.intro⟩ (by decide +kernel)

theorem span3205897 {m : ℕ} (lo : 3205897 ≤ m) (hi : m < 3205903) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205897
  · simpa only [same] using at3205897
  · exact False.elim (no_prime_in_gap (start:=3205898) (ds:=[2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)

private def table3205903 : List Entry := [⟨2,2,7,10277814045241⟩,⟨3,9,2,10277814045377⟩,⟨11,10,3,10277814045361⟩,⟨27,12,8,10277814044851⟩,⟨2,17,5,10277814043789⟩,⟨3,15,13,10277813990513⟩,⟨11,16,6,10277814044369⟩,⟨27,19,9,10277814040099⟩]
private theorem at3205903 : Packed 3205903 :=
  packed_of_table table3205903 (by decide +kernel) ⟨p10277814045241,p10277814045377,p10277814045361,p10277814044851,p10277814043789,p10277813990513,p10277814044369,p10277814040099,True.intro⟩ (by decide +kernel)

theorem span3205903 {m : ℕ} (lo : 3205903 ≤ m) (hi : m < 3205907) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205903
  · simpa only [same] using at3205903
  · exact False.elim (no_prime_in_gap (start:=3205904) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205907 : List Entry := [⟨2,17,5,10277839691029⟩,⟨3,14,3,10277839692271⟩,⟨11,4,9,10277839691501⟩,⟨27,10,6,10277839692557⟩,⟨2,19,8,10277839688029⟩,⟨3,3,11,10277839684729⟩,⟨11,2,12,10277839671923⟩,⟨27,15,10,10277839689041⟩]
private theorem at3205907 : Packed 3205907 :=
  packed_of_table table3205907 (by decide +kernel) ⟨p10277839691029,p10277839692271,p10277839691501,p10277839692557,p10277839688029,p10277839684729,p10277839671923,p10277839689041,True.intro⟩ (by decide +kernel)

theorem span3205907 {m : ℕ} (lo : 3205907 ≤ m) (hi : m < 3205919) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205907
  · simpa only [same] using at3205907
  · exact False.elim (no_prime_in_gap (start:=3205908) (ds:=[2,7,2,3,2,41,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205919 : List Entry := [⟨2,10,7,10277916634339⟩,⟨3,12,4,10277916634411⟩,⟨11,16,3,10277916633581⟩,⟨27,5,6,10277916634519⟩,⟨2,2,11,10277916626641⟩,⟨3,14,9,10277916633031⟩,⟨11,9,10,10277916631513⟩,⟨27,21,2,10277916623641⟩]
private theorem at3205919 : Packed 3205919 :=
  packed_of_table table3205919 (by decide +kernel) ⟨p10277916634339,p10277916634411,p10277916633581,p10277916634519,p10277916626641,p10277916633031,p10277916631513,p10277916623641,True.intro⟩ (by decide +kernel)

theorem span3205919 {m : ℕ} (lo : 3205919 ≤ m) (hi : m < 3205949) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205919
  · simpa only [same] using at3205919
  · exact False.elim (no_prime_in_gap (start:=3205920) (ds:=[2,29,2,3,2,5,2,19,2,3,2,1069,2,347,2,3,2,7,2,11,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205949 : List Entry := [⟨2,4,2,10278108990599⟩,⟨3,17,3,10278108989003⟩,⟨11,9,5,10278108990553⟩,⟨27,2,6,10278108990563⟩,⟨2,11,8,10278108990073⟩,⟨3,3,10,10278108987577⟩,⟨11,18,7,10278108987859⟩,⟨27,7,9,10278108989459⟩]
private theorem at3205949 : Packed 3205949 :=
  packed_of_table table3205949 (by decide +kernel) ⟨p10278108990599,p10278108989003,p10278108990553,p10278108990563,p10278108990073,p10278108987577,p10278108987859,p10278108989459,True.intro⟩ (by decide +kernel)

theorem span3205949 {m : ℕ} (lo : 3205949 ≤ m) (hi : m < 3205957) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205949
  · simpa only [same] using at3205949
  · exact False.elim (no_prime_in_gap (start:=3205950) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3205957 : List Entry := [⟨2,13,4,10278160285609⟩,⟨3,5,3,10278160285843⟩,⟨11,4,6,10278160285793⟩,⟨27,11,9,10278160284631⟩,⟨2,7,8,10278160285397⟩,⟨3,3,7,10278160285681⟩,⟨11,12,5,10278160285691⟩,⟨27,21,2,10278160274929⟩]
private theorem at3205957 : Packed 3205957 :=
  packed_of_table table3205957 (by decide +kernel) ⟨p10278160285609,p10278160285843,p10278160285793,p10278160284631,p10278160285397,p10278160285681,p10278160285691,p10278160274929,True.intro⟩ (by decide +kernel)

theorem span3205957 {m : ℕ} (lo : 3205957 ≤ m) (hi : m < 3205973) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205957
  · simpa only [same] using at3205957
  · exact False.elim (no_prime_in_gap (start:=3205958) (ds:=[2,3,2,11,2,131,2,3,2,547,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205973 : List Entry := [⟨2,8,11,10278262868789⟩,⟨3,14,6,10278262876291⟩,⟨11,18,4,10278262874147⟩,⟨27,11,3,10278262876663⟩,⟨2,20,10,10278262866941⟩,⟨3,15,5,10278262876097⟩,⟨11,5,12,10278262855999⟩,⟨27,6,8,10278262876307⟩]
private theorem at3205973 : Packed 3205973 :=
  packed_of_table table3205973 (by decide +kernel) ⟨p10278262868789,p10278262876291,p10278262874147,p10278262876663,p10278262866941,p10278262876097,p10278262855999,p10278262876307,True.intro⟩ (by decide +kernel)

theorem span3205973 {m : ℕ} (lo : 3205973 ≤ m) (hi : m < 3205981) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205973
  · simpa only [same] using at3205973
  · exact False.elim (no_prime_in_gap (start:=3205974) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3205981 : List Entry := [⟨2,7,4,10278314172341⟩,⟨3,13,3,10278314172127⟩,⟨11,10,6,10278314172253⟩,⟨27,5,9,10278314171227⟩,⟨2,16,5,10278314171351⟩,⟨3,18,7,10278314169611⟩,⟨11,15,10,10278314168737⟩,⟨27,17,15,10278313798691⟩]
private theorem at3205981 : Packed 3205981 :=
  packed_of_table table3205981 (by decide +kernel) ⟨p10278314172341,p10278314172127,p10278314172253,p10278314171227,p10278314171351,p10278314169611,p10278314168737,p10278313798691,True.intro⟩ (by decide +kernel)

theorem span3205981 {m : ℕ} (lo : 3205981 ≤ m) (hi : m < 3205997) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205981
  · simpa only [same] using at3205981
  · exact False.elim (no_prime_in_gap (start:=3205982) (ds:=[2,3,2,5,2,941,2,3,2,443,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205997 : List Entry := [⟨2,17,8,10278416761973⟩,⟨3,15,7,10278416763233⟩,⟨11,9,5,10278416763961⟩,⟨27,13,3,10278416763799⟩,⟨2,22,4,10278416746291⟩,⟨3,6,10,10278416760979⟩,⟨11,16,6,10278416762969⟩,⟨27,2,9,10278416762879⟩]
private theorem at3205997 : Packed 3205997 :=
  packed_of_table table3205997 (by decide +kernel) ⟨p10278416761973,p10278416763233,p10278416763961,p10278416763799,p10278416746291,p10278416760979,p10278416762969,p10278416762879,True.intro⟩ (by decide +kernel)

theorem span3205997 {m : ℕ} (lo : 3205997 ≤ m) (hi : m < 3205999) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205997
  · simpa only [same] using at3205997
  · exact False.elim (no_prime_in_gap (start:=3205998) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3205999 : List Entry := [⟨2,10,7,10278429587779⟩,⟨3,6,5,10278429587971⟩,⟨11,9,11,10278429580057⟩,⟨27,12,8,10278429587443⟩,⟨2,8,10,10278429584957⟩,⟨3,11,3,10278429587911⟩,⟨11,21,4,10278429577057⟩,⟨27,2,9,10278429586871⟩]
private theorem at3205999 : Packed 3205999 :=
  packed_of_table table3205999 (by decide +kernel) ⟨p10278429587779,p10278429587971,p10278429580057,p10278429587443,p10278429584957,p10278429587911,p10278429577057,p10278429586871,True.intro⟩ (by decide +kernel)

theorem span3205999 {m : ℕ} (lo : 3205999 ≤ m) (hi : m < 3206009) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205999
  · simpa only [same] using at3205999
  · exact False.elim (no_prime_in_gap (start:=3206000) (ds:=[2,3,2,19,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
