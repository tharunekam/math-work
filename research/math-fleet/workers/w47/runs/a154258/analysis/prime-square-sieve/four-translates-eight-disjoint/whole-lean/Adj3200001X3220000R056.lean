import AdjacentEightKernel
import Adj3200001X3220000P250
import Adj3200001X3220000P251

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3208043 : List Entry := [⟨2,19,4,10291539885661⟩,⟨3,10,3,10291539889793⟩,⟨11,12,5,10291539889691⟩,⟨27,2,6,10291539889811⟩,⟨2,4,13,10291539835559⟩,⟨3,15,7,10291539889073⟩,⟨11,8,9,10291539888683⟩,⟨27,6,8,10291539889427⟩]
private theorem at3208043 : Packed 3208043 :=
  packed_of_table table3208043 (by decide +kernel) ⟨p10291539885661,p10291539889793,p10291539889691,p10291539889811,p10291539835559,p10291539889073,p10291539888683,p10291539889427,True.intro⟩ (by decide +kernel)

theorem span3208043 {m : ℕ} (lo : 3208043 ≤ m) (hi : m < 3208091) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208043
  · simpa only [same] using at3208043
  · exact False.elim (no_prime_in_gap (start:=3208044) (ds:=[2,5,2,3,2,13,2,7,2,3,2,5,2,293,2,3,2,229,2,23,2,3,2,29,2,1069,2,3,2,11,2,5,2,3,2,7,2,97,2,3,2,5,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208091 : List Entry := [⟨2,7,4,10291847864261⟩,⟨3,2,6,10291847864219⟩,⟨11,9,10,10291847861233⟩,⟨27,6,7,10291847864131⟩,⟨2,20,11,10291847849597⟩,⟨3,18,2,10291847861699⟩,⟨11,15,13,10291847809393⟩,⟨27,5,9,10291847863147⟩]
private theorem at3208091 : Packed 3208091 :=
  packed_of_table table3208091 (by decide +kernel) ⟨p10291847864261,p10291847864219,p10291847861233,p10291847864131,p10291847849597,p10291847861699,p10291847809393,p10291847863147,True.intro⟩ (by decide +kernel)

theorem span3208091 {m : ℕ} (lo : 3208091 ≤ m) (hi : m < 3208103) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208091
  · simpa only [same] using at3208091
  · exact False.elim (no_prime_in_gap (start:=3208092) (ds:=[2,7,2,3,2,31,2,461,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208103 : List Entry := [⟨2,2,4,10291924858601⟩,⟨3,5,3,10291924858603⟩,⟨11,7,6,10291924858543⟩,⟨27,15,5,10291924858001⟩,⟨2,23,11,10291924822033⟩,⟨3,18,10,10291924853003⟩,⟨11,3,8,10291924858177⟩,⟨27,11,9,10291924857391⟩]
private theorem at3208103 : Packed 3208103 :=
  packed_of_table table3208103 (by decide +kernel) ⟨p10291924858601,p10291924858603,p10291924858543,p10291924858001,p10291924822033,p10291924853003,p10291924858177,p10291924857391,True.intro⟩ (by decide +kernel)

theorem span3208103 {m : ℕ} (lo : 3208103 ≤ m) (hi : m < 3208123) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208103
  · simpa only [same] using at3208103
  · exact False.elim (no_prime_in_gap (start:=3208104) (ds:=[2,5,2,3,2,23,2,79,2,3,2,5,2,11,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3208123 : List Entry := [⟨2,2,4,10292053183121⟩,⟨3,5,3,10292053183123⟩,⟨11,7,6,10292053183063⟩,⟨27,11,9,10292053181911⟩,⟨2,10,5,10292053183051⟩,⟨3,15,10,10292053179497⟩,⟨11,9,7,10292053182937⟩,⟨27,21,2,10292053172209⟩]
private theorem at3208123 : Packed 3208123 :=
  packed_of_table table3208123 (by decide +kernel) ⟨p10292053183121,p10292053183123,p10292053183063,p10292053181911,p10292053183051,p10292053179497,p10292053182937,p10292053172209,True.intro⟩ (by decide +kernel)

theorem span3208123 {m : ℕ} (lo : 3208123 ≤ m) (hi : m < 3208151) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208123
  · simpa only [same] using at3208123
  · exact False.elim (no_prime_in_gap (start:=3208124) (ds:=[2,3,2,13,2,137,2,3,2,853,2,5,2,3,2,11,2,103,2,3,2,5,2,127,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208151 : List Entry := [⟨2,16,5,10292232837791⟩,⟨3,11,3,10292232838711⟩,⟨11,15,2,10292232838201⟩,⟨27,6,8,10292232838379⟩,⟨2,23,4,10292232810137⟩,⟨3,5,9,10292232837643⟩,⟨11,17,6,10292232837151⟩,⟨27,21,10,10292232824857⟩]
private theorem at3208151 : Packed 3208151 :=
  packed_of_table table3208151 (by decide +kernel) ⟨p10292232837791,p10292232838711,p10292232838201,p10292232838379,p10292232810137,p10292232837643,p10292232837151,p10292232824857,True.intro⟩ (by decide +kernel)

theorem span3208151 {m : ℕ} (lo : 3208151 ≤ m) (hi : m < 3208193) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208151
  · simpa only [same] using at3208151
  · exact False.elim (no_prime_in_gap (start:=3208152) (ds:=[2,13,2,3,2,397,2,31,2,3,2,7,2,5,2,3,2,19,2,1013,2,3,2,5,2,7,2,3,2,107,2,11,2,3,2,43,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208193 : List Entry := [⟨2,2,4,10292502325241⟩,⟨3,6,5,10292502325219⟩,⟨11,24,11,10292502270971⟩,⟨27,15,7,10292502324497⟩,⟨2,11,8,10292502324721⟩,⟨3,19,6,10292502321007⟩,⟨11,18,14,10292502180547⟩,⟨27,7,9,10292502324107⟩]
private theorem at3208193 : Packed 3208193 :=
  packed_of_table table3208193 (by decide +kernel) ⟨p10292502325241,p10292502325219,p10292502270971,p10292502324497,p10292502324721,p10292502321007,p10292502180547,p10292502324107,True.intro⟩ (by decide +kernel)

theorem span3208193 {m : ℕ} (lo : 3208193 ≤ m) (hi : m < 3208211) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208193
  · simpa only [same] using at3208193
  · exact False.elim (no_prime_in_gap (start:=3208194) (ds:=[2,5,2,3,2,83,2,23,2,3,2,5,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208211 : List Entry := [⟨2,7,4,10292617820501⟩,⟨3,3,5,10292617820497⟩,⟨11,8,6,10292617820447⟩,⟨27,6,7,10292617820371⟩,⟨2,11,8,10292617819993⟩,⟨3,22,3,10292617802809⟩,⟨11,14,12,10292617799419⟩,⟨27,15,2,10292617819937⟩]
private theorem at3208211 : Packed 3208211 :=
  packed_of_table table3208211 (by decide +kernel) ⟨p10292617820501,p10292617820497,p10292617820447,p10292617820371,p10292617819993,p10292617802809,p10292617799419,p10292617819937,True.intro⟩ (by decide +kernel)

theorem span3208211 {m : ℕ} (lo : 3208211 ≤ m) (hi : m < 3208213) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208211
  · simpa only [same] using at3208211
  · exact False.elim (no_prime_in_gap (start:=3208212) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3208213 : List Entry := [⟨2,4,5,10292630653343⟩,⟨3,2,6,10292630653307⟩,⟨11,15,2,10292630652769⟩,⟨27,13,3,10292630653159⟩,⟨2,7,8,10292630652917⟩,⟨3,14,9,10292630651839⟩,⟨11,5,12,10292630632639⟩,⟨27,6,10,10292630650363⟩]
private theorem at3208213 : Packed 3208213 :=
  packed_of_table table3208213 (by decide +kernel) ⟨p10292630653343,p10292630653307,p10292630652769,p10292630653159,p10292630652917,p10292630651839,p10292630632639,p10292630650363,True.intro⟩ (by decide +kernel)

theorem span3208213 {m : ℕ} (lo : 3208213 ≤ m) (hi : m < 3208253) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208213
  · simpa only [same] using at3208213
  · exact False.elim (no_prime_in_gap (start:=3208214) (ds:=[2,3,2,179,2,7,2,3,2,17,2,5,2,3,2,919,2,13,2,3,2,5,2,167,2,3,2,29,2,59,2,3,2,7,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208253 : List Entry := [⟨2,5,4,10292887311997⟩,⟨3,6,2,10292887312003⟩,⟨11,7,6,10292887311943⟩,⟨27,3,8,10292887311593⟩,⟨2,2,7,10292887311841⟩,⟨3,13,9,10292887310623⟩,⟨11,16,3,10292887311029⟩,⟨27,14,12,10292887290923⟩]
private theorem at3208253 : Packed 3208253 :=
  packed_of_table table3208253 (by decide +kernel) ⟨p10292887311997,p10292887312003,p10292887311943,p10292887311593,p10292887311841,p10292887310623,p10292887311029,p10292887290923,True.intro⟩ (by decide +kernel)

theorem span3208253 {m : ℕ} (lo : 3208253 ≤ m) (hi : m < 3208319) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208253
  · simpa only [same] using at3208253
  · exact False.elim (no_prime_in_gap (start:=3208254) (ds:=[2,5,2,3,2,139,2,7,2,3,2,5,2,47,2,3,2,11,2,43,2,3,2,71,2,887,2,3,2,13,2,5,2,3,2,7,2,17,2,3,2,5,2,151,2,3,2,223,2,7,2,3,2,37,2,13,2,3,2,691,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208319 : List Entry := [⟨2,8,7,10293310805573⟩,⟨3,12,4,10293310805611⟩,⟨11,3,8,10293310805329⟩,⟨27,10,6,10293310805669⟩,⟨2,2,10,10293310802737⟩,⟨3,15,2,10293310805153⟩,⟨11,17,3,10293310804171⟩,⟨27,5,9,10293310804627⟩]
private theorem at3208319 : Packed 3208319 :=
  packed_of_table table3208319 (by decide +kernel) ⟨p10293310805573,p10293310805611,p10293310805329,p10293310805669,p10293310802737,p10293310805153,p10293310804171,p10293310804627,True.intro⟩ (by decide +kernel)

theorem span3208319 {m : ℕ} (lo : 3208319 ≤ m) (hi : m < 3208327) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208319
  · simpa only [same] using at3208319
  · exact False.elim (no_prime_in_gap (start:=3208320) (ds:=[2,19,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
