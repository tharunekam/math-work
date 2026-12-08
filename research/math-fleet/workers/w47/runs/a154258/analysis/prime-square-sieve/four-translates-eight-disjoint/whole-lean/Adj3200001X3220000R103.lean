import AdjacentEightKernel
import Adj3200001X3220000P290

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3215099 : List Entry := [⟨2,4,2,10336861579799⟩,⟨3,5,9,10336861578643⟩,⟨11,18,4,10336861577219⟩,⟨27,17,6,10336861578167⟩,⟨2,23,10,10336861548121⟩,⟨3,30,5,10336860747739⟩,⟨11,11,12,10336861558987⟩,⟨27,6,11,10336861571899⟩]
private theorem at3215099 : Packed 3215099 :=
  packed_of_table table3215099 (by decide +kernel) ⟨p10336861579799,p10336861578643,p10336861577219,p10336861578167,p10336861548121,p10336860747739,p10336861558987,p10336861571899,True.intro⟩ (by decide +kernel)

theorem span3215099 {m : ℕ} (lo : 3215099 ≤ m) (hi : m < 3215111) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215099
  · simpa only [same] using at3215099
  · exact False.elim (no_prime_in_gap (start:=3215100) (ds:=[2,23,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215111 : List Entry := [⟨2,10,10,10336938739243⟩,⟨3,6,4,10336938742307⟩,⟨11,15,7,10336938741553⟩,⟨27,14,3,10336938741967⟩,⟨2,20,5,10336938735533⟩,⟨3,2,6,10336938742259⟩,⟨11,18,8,10336938739307⟩,⟨27,7,9,10336938741179⟩]
private theorem at3215111 : Packed 3215111 :=
  packed_of_table table3215111 (by decide +kernel) ⟨p10336938739243,p10336938742307,p10336938741553,p10336938741967,p10336938735533,p10336938742259,p10336938739307,p10336938741179,True.intro⟩ (by decide +kernel)

theorem span3215111 {m : ℕ} (lo : 3215111 ≤ m) (hi : m < 3215117) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215111
  · simpa only [same] using at3215111
  · exact False.elim (no_prime_in_gap (start:=3215112) (ds:=[2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215117 : List Entry := [⟨2,7,4,10336977323669⟩,⟨3,2,6,10336977323627⟩,⟨11,16,3,10336977322709⟩,⟨27,13,9,10336977322327⟩,⟨2,23,10,10336977292009⟩,⟨3,6,8,10336977323243⟩,⟨11,18,5,10336977321091⟩,⟨27,27,7,10336977127129⟩]
private theorem at3215117 : Packed 3215117 :=
  packed_of_table table3215117 (by decide +kernel) ⟨p10336977323669,p10336977323627,p10336977322709,p10336977322327,p10336977292009,p10336977323243,p10336977321091,p10336977127129,True.intro⟩ (by decide +kernel)

theorem span3215117 {m : ℕ} (lo : 3215117 ≤ m) (hi : m < 3215119) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215117
  · simpa only [same] using at3215117
  · exact False.elim (no_prime_in_gap (start:=3215118) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3215119 : List Entry := [⟨2,5,4,10336990184149⟩,⟨3,3,5,10336990184137⟩,⟨11,12,7,10336990183859⟩,⟨27,7,6,10336990184111⟩,⟨2,8,2,10336990184141⟩,⟨3,15,10,10336990180529⟩,⟨11,24,11,10336990129883⟩,⟨27,10,9,10336990182977⟩]
private theorem at3215119 : Packed 3215119 :=
  packed_of_table table3215119 (by decide +kernel) ⟨p10336990184149,p10336990184137,p10336990183859,p10336990184111,p10336990184141,p10336990180529,p10336990129883,p10336990182977,True.intro⟩ (by decide +kernel)

theorem span3215119 {m : ℕ} (lo : 3215119 ≤ m) (hi : m < 3215131) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215119
  · simpa only [same] using at3215119
  · exact False.elim (no_prime_in_gap (start:=3215120) (ds:=[2,3,2,19,2,5,2,3,2,47,2]) (by decide +kernel) (by omega) hi prime)

private def table3215131 : List Entry := [⟨2,7,7,10337067346981⟩,⟨3,11,6,10337067347011⟩,⟨11,12,5,10337067347003⟩,⟨27,14,3,10337067346807⟩,⟨2,17,4,10337067345557⟩,⟨3,3,11,10337067339241⟩,⟨11,16,9,10337067345029⟩,⟨27,15,2,10337067346577⟩]
private theorem at3215131 : Packed 3215131 :=
  packed_of_table table3215131 (by decide +kernel) ⟨p10337067346981,p10337067347011,p10337067347003,p10337067346807,p10337067345557,p10337067339241,p10337067345029,p10337067346577,True.intro⟩ (by decide +kernel)

theorem span3215131 {m : ℕ} (lo : 3215131 ≤ m) (hi : m < 3215137) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215131
  · simpa only [same] using at3215131
  · exact False.elim (no_prime_in_gap (start:=3215132) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3215137 : List Entry := [⟨2,4,2,10337105928767⟩,⟨3,6,8,10337105928323⟩,⟨11,12,7,10337105928467⟩,⟨27,19,3,10337105924611⟩,⟨2,13,4,10337105928529⟩,⟨3,22,15,10337105538961⟩,⟨11,18,13,10337105871907⟩,⟨27,8,12,10337105908039⟩]
private theorem at3215137 : Packed 3215137 :=
  packed_of_table table3215137 (by decide +kernel) ⟨p10337105928767,p10337105928323,p10337105928467,p10337105924611,p10337105928529,p10337105538961,p10337105871907,p10337105908039,True.intro⟩ (by decide +kernel)

theorem span3215137 {m : ℕ} (lo : 3215137 ≤ m) (hi : m < 3215141) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215137
  · simpa only [same] using at3215137
  · exact False.elim (no_prime_in_gap (start:=3215138) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215141 : List Entry := [⟨2,5,8,10337131649437⟩,⟨3,2,3,10337131649879⟩,⟨11,15,7,10337131649113⟩,⟨27,17,6,10337131648247⟩,⟨2,20,13,10337131588829⟩,⟨3,3,10,10337131646857⟩,⟨11,18,2,10337131647307⟩,⟨27,19,9,10337131644571⟩]
private theorem at3215141 : Packed 3215141 :=
  packed_of_table table3215141 (by decide +kernel) ⟨p10337131649437,p10337131649879,p10337131649113,p10337131648247,p10337131588829,p10337131646857,p10337131647307,p10337131644571,True.intro⟩ (by decide +kernel)

theorem span3215141 {m : ℕ} (lo : 3215141 ≤ m) (hi : m < 3215183) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215141
  · simpa only [same] using at3215141
  · exact False.elim (no_prime_in_gap (start:=3215142) (ds:=[2,29,2,3,2,13,2,7,2,3,2,43,2,5,2,3,2,17,2,19,2,3,2,5,2,233,2,3,2,83,2,13,2,3,2,7,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215183 : List Entry := [⟨2,4,5,10337401723463⟩,⟨3,10,9,10337401722281⟩,⟨11,24,2,10337401677131⟩,⟨27,13,3,10337401723279⟩,⟨2,14,8,10337401722673⟩,⟨3,18,7,10337401720739⟩,⟨11,23,12,10337401674107⟩,⟨27,6,11,10337401715587⟩]
private theorem at3215183 : Packed 3215183 :=
  packed_of_table table3215183 (by decide +kernel) ⟨p10337401723463,p10337401722281,p10337401677131,p10337401723279,p10337401722673,p10337401720739,p10337401674107,p10337401715587,True.intro⟩ (by decide +kernel)

theorem span3215183 {m : ℕ} (lo : 3215183 ≤ m) (hi : m < 3215197) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215183
  · simpa only [same] using at3215183
  · exact False.elim (no_prime_in_gap (start:=3215184) (ds:=[2,5,2,3,2,37,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3215197 : List Entry := [⟨2,2,7,10337491748641⟩,⟨3,11,6,10337491748659⟩,⟨11,15,8,10337491747769⟩,⟨27,18,2,10337491746251⟩,⟨2,13,4,10337491748569⟩,⟨3,9,11,10337491740857⟩,⟨11,20,3,10337491742051⟩,⟨27,8,12,10337491728079⟩]
private theorem at3215197 : Packed 3215197 :=
  packed_of_table table3215197 (by decide +kernel) ⟨p10337491748641,p10337491748659,p10337491747769,p10337491746251,p10337491748569,p10337491740857,p10337491742051,p10337491728079,True.intro⟩ (by decide +kernel)

theorem span3215197 {m : ℕ} (lo : 3215197 ≤ m) (hi : m < 3215207) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215197
  · simpa only [same] using at3215197
  · exact False.elim (no_prime_in_gap (start:=3215198) (ds:=[2,3,2,11,2,157,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215207 : List Entry := [⟨2,4,2,10337556052847⟩,⟨3,6,5,10337556052819⟩,⟨11,10,3,10337556052801⟩,⟨27,5,6,10337556052807⟩,⟨2,7,4,10337556052829⟩,⟨3,17,9,10337556050099⟩,⟨11,12,7,10337556052547⟩,⟨27,21,8,10337556041489⟩]
private theorem at3215207 : Packed 3215207 :=
  packed_of_table table3215207 (by decide +kernel) ⟨p10337556052847,p10337556052819,p10337556052801,p10337556052807,p10337556052829,p10337556050099,p10337556052547,p10337556041489,True.intro⟩ (by decide +kernel)

theorem span3215207 {m : ℕ} (lo : 3215207 ≤ m) (hi : m < 3215213) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215207
  · simpa only [same] using at3215207
  · exact False.elim (no_prime_in_gap (start:=3215208) (ds:=[2,139,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
