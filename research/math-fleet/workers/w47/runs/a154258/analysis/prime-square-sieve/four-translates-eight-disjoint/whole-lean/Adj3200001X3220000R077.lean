import AdjacentEightKernel
import Adj3200001X3220000P268
import Adj3200001X3220000P269

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3211129 : List Entry := [⟨2,2,4,10311349454633⟩,⟨3,19,6,10311349450399⟩,⟨11,9,7,10311349454449⟩,⟨27,15,2,10311349454057⟩,⟨2,20,10,10311349444853⟩,⟨3,21,5,10311349443673⟩,⟨11,16,3,10311349453661⟩,⟨27,5,12,10311349433927⟩]
private theorem at3211129 : Packed 3211129 :=
  packed_of_table table3211129 (by decide +kernel) ⟨p10311349454633,p10311349450399,p10311349454449,p10311349454057,p10311349444853,p10311349443673,p10311349453661,p10311349433927,True.intro⟩ (by decide +kernel)

theorem span3211129 {m : ℕ} (lo : 3211129 ≤ m) (hi : m < 3211151) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211129
  · simpa only [same] using at3211129
  · exact False.elim (no_prime_in_gap (start:=3211130) (ds:=[2,3,2,19,2,5,2,3,2,1181,2,29,2,3,2,5,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211151 : List Entry := [⟨2,2,5,10311490744777⟩,⟨3,9,7,10311490744601⟩,⟨11,15,2,10311490744201⟩,⟨27,14,3,10311490744447⟩,⟨2,7,8,10311490744349⟩,⟨3,11,9,10311490743559⟩,⟨11,21,4,10311490733857⟩,⟨27,17,6,10311490743167⟩]
private theorem at3211151 : Packed 3211151 :=
  packed_of_table table3211151 (by decide +kernel) ⟨p10311490744777,p10311490744601,p10311490744201,p10311490744447,p10311490744349,p10311490743559,p10311490733857,p10311490743167,True.intro⟩ (by decide +kernel)

theorem span3211151 {m : ℕ} (lo : 3211151 ≤ m) (hi : m < 3211163) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211151
  · simpa only [same] using at3211151
  · exact False.elim (no_prime_in_gap (start:=3211152) (ds:=[2,11,2,3,2,373,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211163 : List Entry := [⟨2,7,7,10311567812389⟩,⟨3,9,2,10311567812537⟩,⟨11,3,8,10311567812137⟩,⟨27,14,9,10311567811063⟩,⟨2,17,10,10311567807949⟩,⟨3,11,6,10311567812419⟩,⟨11,15,11,10311567804049⟩,⟨27,19,3,10311567808411⟩]
private theorem at3211163 : Packed 3211163 :=
  packed_of_table table3211163 (by decide +kernel) ⟨p10311567812389,p10311567812537,p10311567812137,p10311567811063,p10311567807949,p10311567812419,p10311567804049,p10311567808411,True.intro⟩ (by decide +kernel)

theorem span3211163 {m : ℕ} (lo : 3211163 ≤ m) (hi : m < 3211189) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211163
  · simpa only [same] using at3211163
  · exact False.elim (no_prime_in_gap (start:=3211164) (ds:=[2,5,2,3,2,13,2,19,2,3,2,5,2,107,2,3,2,17,2,1783,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3211189 : List Entry := [⟨2,2,4,10311734793713⟩,⟨3,7,3,10311734793707⟩,⟨11,9,2,10311734793697⟩,⟨27,11,9,10311734792503⟩,⟨2,10,5,10311734793643⟩,⟨3,3,10,10311734790697⟩,⟨11,18,14,10311734649019⟩,⟨27,15,11,10311734785217⟩]
private theorem at3211189 : Packed 3211189 :=
  packed_of_table table3211189 (by decide +kernel) ⟨p10311734793713,p10311734793707,p10311734793697,p10311734792503,p10311734793643,p10311734790697,p10311734649019,p10311734785217,True.intro⟩ (by decide +kernel)

theorem span3211189 {m : ℕ} (lo : 3211189 ≤ m) (hi : m < 3211207) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211189
  · simpa only [same] using at3211189
  · exact False.elim (no_prime_in_gap (start:=3211190) (ds:=[2,3,2,37,2,5,2,3,2,29,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3211207 : List Entry := [⟨2,4,2,10311850396847⟩,⟨3,2,6,10311850396787⟩,⟨11,9,4,10311850396817⟩,⟨27,21,7,10311850385761⟩,⟨2,17,5,10311850395229⟩,⟨3,13,9,10311850395463⟩,⟨11,15,8,10311850395809⟩,⟨27,22,3,10311850379161⟩]
private theorem at3211207 : Packed 3211207 :=
  packed_of_table table3211207 (by decide +kernel) ⟨p10311850396847,p10311850396787,p10311850396817,p10311850385761,p10311850395229,p10311850395463,p10311850395809,p10311850379161,True.intro⟩ (by decide +kernel)

theorem span3211207 {m : ℕ} (lo : 3211207 ≤ m) (hi : m < 3211213) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211207
  · simpa only [same] using at3211207
  · exact False.elim (no_prime_in_gap (start:=3211208) (ds:=[2,3,2,1709,2]) (by decide +kernel) (by omega) hi prime)

private def table3211213 : List Entry := [⟨2,11,8,10311888930841⟩,⟨3,18,11,10311888920867⟩,⟨11,23,3,10311888902719⟩,⟨27,12,4,10311888931243⟩,⟨2,4,10,10311888928343⟩,⟨3,13,12,10311888910403⟩,⟨11,24,5,10311888884987⟩,⟨27,9,7,10311888931193⟩]
private theorem at3211213 : Packed 3211213 :=
  packed_of_table table3211213 (by decide +kernel) ⟨p10311888930841,p10311888920867,p10311888902719,p10311888931243,p10311888928343,p10311888910403,p10311888884987,p10311888931193,True.intro⟩ (by decide +kernel)

theorem span3211213 {m : ℕ} (lo : 3211213 ≤ m) (hi : m < 3211279) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211213
  · simpa only [same] using at3211213
  · exact False.elim (no_prime_in_gap (start:=3211214) (ds:=[2,3,2,53,2,11,2,3,2,61,2,5,2,3,2,7,2,103,2,3,2,5,2,23,2,3,2,11,2,7,2,3,2,13,2,17,2,3,2,1663,2,5,2,3,2,31,2,277,2,3,2,5,2,37,2,3,2,7,2,13,2,3,2,947,2]) (by decide +kernel) (by omega) hi prime)

private def table3211279 : List Entry := [⟨2,2,5,10312312815817⟩,⟨3,6,7,10312312815667⟩,⟨11,4,9,10312312814693⟩,⟨27,5,6,10312312815799⟩,⟨2,11,8,10312312815313⟩,⟨3,3,11,10312312807921⟩,⟨11,9,10,10312312812793⟩,⟨27,14,3,10312312815487⟩]
private theorem at3211279 : Packed 3211279 :=
  packed_of_table table3211279 (by decide +kernel) ⟨p10312312815817,p10312312815667,p10312312814693,p10312312815799,p10312312815313,p10312312807921,p10312312812793,p10312312815487,True.intro⟩ (by decide +kernel)

theorem span3211279 {m : ℕ} (lo : 3211279 ≤ m) (hi : m < 3211289) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211279
  · simpa only [same] using at3211279
  · exact False.elim (no_prime_in_gap (start:=3211280) (ds:=[2,3,2,17,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211289 : List Entry := [⟨2,7,4,10312377041501⟩,⟨3,14,3,10312377041143⟩,⟨11,10,6,10312377041413⟩,⟨27,5,9,10312377040387⟩,⟨2,23,7,10312377012697⟩,⟨3,8,12,10312377020767⟩,⟨11,12,2,10312377041387⟩,⟨27,18,5,10312377038939⟩]
private theorem at3211289 : Packed 3211289 :=
  packed_of_table table3211289 (by decide +kernel) ⟨p10312377041501,p10312377041143,p10312377041413,p10312377040387,p10312377012697,p10312377020767,p10312377041387,p10312377038939,True.intro⟩ (by decide +kernel)

theorem span3211289 {m : ℕ} (lo : 3211289 ≤ m) (hi : m < 3211291) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211289
  · simpa only [same] using at3211289
  · exact False.elim (no_prime_in_gap (start:=3211290) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3211291 : List Entry := [⟨2,2,5,10312389886657⟩,⟨3,3,8,10312389886241⟩,⟨11,10,6,10312389886573⟩,⟨27,4,12,10312389865969⟩,⟨2,7,7,10312389886501⟩,⟨3,14,9,10312389885151⟩,⟨11,9,10,10312389883633⟩,⟨27,23,3,10312389858047⟩]
private theorem at3211291 : Packed 3211291 :=
  packed_of_table table3211291 (by decide +kernel) ⟨p10312389886657,p10312389886241,p10312389886573,p10312389865969,p10312389886501,p10312389885151,p10312389883633,p10312389858047,True.intro⟩ (by decide +kernel)

theorem span3211291 {m : ℕ} (lo : 3211291 ≤ m) (hi : m < 3211301) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211291
  · simpa only [same] using at3211291
  · exact False.elim (no_prime_in_gap (start:=3211292) (ds:=[2,3,2,5,2,197,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211301 : List Entry := [⟨2,7,4,10312454112581⟩,⟨3,6,7,10312454112427⟩,⟨11,9,8,10312454112137⟩,⟨27,18,2,10312454110043⟩,⟨2,2,10,10312454109577⟩,⟨3,21,5,10312454101633⟩,⟨11,16,3,10312454111621⟩,⟨27,15,11,10312454104097⟩]
private theorem at3211301 : Packed 3211301 :=
  packed_of_table table3211301 (by decide +kernel) ⟨p10312454112581,p10312454112427,p10312454112137,p10312454110043,p10312454109577,p10312454101633,p10312454111621,p10312454104097,True.intro⟩ (by decide +kernel)

theorem span3211301 {m : ℕ} (lo : 3211301 ≤ m) (hi : m < 3211303) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211301
  · simpa only [same] using at3211301
  · exact False.elim (no_prime_in_gap (start:=3211302) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
