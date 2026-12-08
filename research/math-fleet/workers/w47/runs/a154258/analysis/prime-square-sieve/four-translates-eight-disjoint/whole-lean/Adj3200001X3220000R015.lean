import AdjacentEightKernel
import Adj3200001X3220000P216
import Adj3200001X3220000P217

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3202079 : List Entry := [⟨2,4,7,10253309922071⟩,⟨3,13,3,10253309922007⟩,⟨11,12,11,10253309914187⟩,⟨27,5,6,10253309922199⟩,⟨2,17,10,10253309917621⟩,⟨3,22,12,10253309883797⟩,⟨11,25,9,10253309846071⟩,⟨27,6,8,10253309921819⟩]
private theorem at3202079 : Packed 3202079 :=
  packed_of_table table3202079 (by decide +kernel) ⟨p10253309922071,p10253309922007,p10253309914187,p10253309922199,p10253309917621,p10253309883797,p10253309846071,p10253309921819,True.intro⟩ (by decide +kernel)

theorem span3202079 {m : ℕ} (lo : 3202079 ≤ m) (hi : m < 3202097) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202079
  · simpa only [same] using at3202079
  · exact False.elim (no_prime_in_gap (start:=3202080) (ds:=[2,43,2,3,2,5,2,7,2,3,2,37,2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202097 : List Entry := [⟨2,10,5,10253425197331⟩,⟨3,3,4,10253425197401⟩,⟨11,15,8,10253425196369⟩,⟨27,14,9,10253425195903⟩,⟨2,7,7,10253425197229⟩,⟨3,2,6,10253425197347⟩,⟨11,5,12,10253425176679⟩,⟨27,6,11,10253425189507⟩]
private theorem at3202097 : Packed 3202097 :=
  packed_of_table table3202097 (by decide +kernel) ⟨p10253425197331,p10253425197401,p10253425196369,p10253425195903,p10253425197229,p10253425197347,p10253425176679,p10253425189507,True.intro⟩ (by decide +kernel)

theorem span3202097 {m : ℕ} (lo : 3202097 ≤ m) (hi : m < 3202099) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202097
  · simpa only [same] using at3202097
  · exact False.elim (no_prime_in_gap (start:=3202098) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3202099 : List Entry := [⟨2,7,4,10253438005781⟩,⟨3,11,3,10253438005711⟩,⟨11,9,5,10253438005753⟩,⟨27,14,6,10253438005387⟩,⟨2,5,8,10253438005357⟩,⟨3,6,7,10253438005627⟩,⟨11,15,10,10253438002177⟩,⟨27,27,2,10253437809409⟩]
private theorem at3202099 : Packed 3202099 :=
  packed_of_table table3202099 (by decide +kernel) ⟨p10253438005781,p10253438005711,p10253438005753,p10253438005387,p10253438005357,p10253438005627,p10253438002177,p10253437809409,True.intro⟩ (by decide +kernel)

theorem span3202099 {m : ℕ} (lo : 3202099 ≤ m) (hi : m < 3202117) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202099
  · simpa only [same] using at3202099
  · exact False.elim (no_prime_in_gap (start:=3202100) (ds:=[2,3,2,17,2,5,2,3,2,199,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3202117 : List Entry := [⟨2,5,4,10253553281677⟩,⟨3,18,7,10253553278939⟩,⟨11,10,9,10253553280489⟩,⟨27,6,8,10253553281267⟩,⟨2,16,5,10253553280679⟩,⟨3,19,3,10253553277507⟩,⟨11,17,6,10253553280039⟩,⟨27,15,10,10253553278081⟩]
private theorem at3202117 : Packed 3202117 :=
  packed_of_table table3202117 (by decide +kernel) ⟨p10253553281677,p10253553278939,p10253553280489,p10253553281267,p10253553280679,p10253553277507,p10253553280039,p10253553278081,True.intro⟩ (by decide +kernel)

theorem span3202117 {m : ℕ} (lo : 3202117 ≤ m) (hi : m < 3202123) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202117
  · simpa only [same] using at3202117
  · exact False.elim (no_prime_in_gap (start:=3202118) (ds:=[2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3202123 : List Entry := [⟨2,4,2,10253591707127⟩,⟨3,5,6,10253591707063⟩,⟨11,9,5,10253591707081⟩,⟨27,3,8,10253591706713⟩,⟨2,10,14,10253591564947⟩,⟨3,16,12,10253591685409⟩,⟨11,15,7,10253591706361⟩,⟨27,2,9,10253591705999⟩]
private theorem at3202123 : Packed 3202123 :=
  packed_of_table table3202123 (by decide +kernel) ⟨p10253591707127,p10253591707063,p10253591707081,p10253591706713,p10253591564947,p10253591685409,p10253591706361,p10253591705999,True.intro⟩ (by decide +kernel)

theorem span3202123 {m : ℕ} (lo : 3202123 ≤ m) (hi : m < 3202139) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202123
  · simpa only [same] using at3202123
  · exact False.elim (no_prime_in_gap (start:=3202124) (ds:=[2,3,2,19,2,7,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202139 : List Entry := [⟨2,10,5,10253694175243⟩,⟨3,18,2,10253694172739⟩,⟨11,15,7,10253694174553⟩,⟨27,11,9,10253694174103⟩,⟨2,7,11,10253694167389⟩,⟨3,23,6,10253694146603⟩,⟨11,17,3,10253694173731⟩,⟨27,3,10,10253694172321⟩]
private theorem at3202139 : Packed 3202139 :=
  packed_of_table table3202139 (by decide +kernel) ⟨p10253694175243,p10253694172739,p10253694174553,p10253694174103,p10253694167389,p10253694146603,p10253694173731,p10253694172321,True.intro⟩ (by decide +kernel)

theorem span3202139 {m : ℕ} (lo : 3202139 ≤ m) (hi : m < 3202153) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202139
  · simpa only [same] using at3202139
  · exact False.elim (no_prime_in_gap (start:=3202140) (ds:=[2,41,2,3,2,5,2,13,2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private def table3202153 : List Entry := [⟨2,2,4,10253783835401⟩,⟨3,5,3,10253783835403⟩,⟨11,12,7,10253783835107⟩,⟨27,9,5,10253783835377⟩,⟨2,13,8,10253783834737⟩,⟨3,14,9,10253783833879⟩,⟨11,18,13,10253783778547⟩,⟨27,7,6,10253783835359⟩]
private theorem at3202153 : Packed 3202153 :=
  packed_of_table table3202153 (by decide +kernel) ⟨p10253783835401,p10253783835403,p10253783835107,p10253783835377,p10253783834737,p10253783833879,p10253783778547,p10253783835359,True.intro⟩ (by decide +kernel)

theorem span3202153 {m : ℕ} (lo : 3202153 ≤ m) (hi : m < 3202163) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202153
  · simpa only [same] using at3202153
  · exact False.elim (no_prime_in_gap (start:=3202154) (ds:=[2,3,2,7,2,149,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202163 : List Entry := [⟨2,4,5,10253847878543⟩,⟨3,10,3,10253847878513⟩,⟨11,3,8,10253847878137⟩,⟨27,2,6,10253847878531⟩,⟨2,7,7,10253847878389⟩,⟨3,11,9,10253847877327⟩,⟨11,17,12,10253847856247⟩,⟨27,18,2,10253847876011⟩]
private theorem at3202163 : Packed 3202163 :=
  packed_of_table table3202163 (by decide +kernel) ⟨p10253847878543,p10253847878513,p10253847878137,p10253847878531,p10253847878389,p10253847877327,p10253847856247,p10253847876011,True.intro⟩ (by decide +kernel)

theorem span3202163 {m : ℕ} (lo : 3202163 ≤ m) (hi : m < 3202169) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202163
  · simpa only [same] using at3202163
  · exact False.elim (no_prime_in_gap (start:=3202164) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202169 : List Entry := [⟨2,2,4,10253886304553⟩,⟨3,7,3,10253886304547⟩,⟨11,9,2,10253886304537⟩,⟨27,11,9,10253886303343⟩,⟨2,10,5,10253886304483⟩,⟨3,13,6,10253886304267⟩,⟨11,12,10,10253886301403⟩,⟨27,14,15,10253885932111⟩]
private theorem at3202169 : Packed 3202169 :=
  packed_of_table table3202169 (by decide +kernel) ⟨p10253886304553,p10253886304547,p10253886304537,p10253886303343,p10253886304483,p10253886304267,p10253886301403,p10253885932111,True.intro⟩ (by decide +kernel)

theorem span3202169 {m : ℕ} (lo : 3202169 ≤ m) (hi : m < 3202181) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202169
  · simpa only [same] using at3202169
  · exact False.elim (no_prime_in_gap (start:=3202170) (ds:=[2,7,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202181 : List Entry := [⟨2,10,4,10253963156699⟩,⟨3,5,9,10253963155603⟩,⟨11,3,8,10253963156329⟩,⟨27,14,3,10253963156407⟩,⟨2,4,11,10253963148839⟩,⟨3,21,10,10253963142793⟩,⟨11,16,6,10253963155721⟩,⟨27,15,7,10253963156009⟩]
private theorem at3202181 : Packed 3202181 :=
  packed_of_table table3202181 (by decide +kernel) ⟨p10253963156699,p10253963155603,p10253963156329,p10253963156407,p10253963148839,p10253963142793,p10253963155721,p10253963156009,True.intro⟩ (by decide +kernel)

theorem span3202181 {m : ℕ} (lo : 3202181 ≤ m) (hi : m < 3202183) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202181
  · simpa only [same] using at3202181
  · exact False.elim (no_prime_in_gap (start:=3202182) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
