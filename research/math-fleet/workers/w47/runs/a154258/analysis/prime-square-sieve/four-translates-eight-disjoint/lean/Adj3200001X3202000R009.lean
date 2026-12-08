import AdjacentEightKernel
import Adj3200001X3202000P037
import Adj3200001X3202000P038

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3202000

private def table3201197 : List Entry := [⟨2,4,2,10247662232807⟩,⟨3,6,5,10247662232779⟩,⟨11,10,6,10247662232701⟩,⟨27,15,10,10247662229201⟩,⟨2,14,8,10247662231993⟩,⟨3,17,3,10247662231211⟩,⟨11,9,7,10247662232617⟩,⟨27,21,11,10247662213969⟩]
private theorem at3201197 : Packed 3201197 :=
  packed_of_table table3201197 (by decide +kernel) ⟨p10247662232807,p10247662232779,p10247662232701,p10247662229201,p10247662231993,p10247662231211,p10247662232617,p10247662213969,True.intro⟩ (by decide +kernel)

theorem span3201197 {m : ℕ} (lo : 3201197 ≤ m) (hi : m < 3201199) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201197
  · simpa only [same] using at3201197
  · exact False.elim (no_prime_in_gap (start:=3201198) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3201199 : List Entry := [⟨2,8,5,10247675037557⟩,⟨3,11,6,10247675037451⟩,⟨11,15,2,10247675037001⟩,⟨27,14,3,10247675037247⟩,⟨2,10,4,10247675037539⟩,⟨3,3,7,10247675037433⟩,⟨11,18,8,10247675034587⟩,⟨27,21,11,10247675018761⟩]
private theorem at3201199 : Packed 3201199 :=
  packed_of_table table3201199 (by decide +kernel) ⟨p10247675037557,p10247675037451,p10247675037001,p10247675037247,p10247675037539,p10247675037433,p10247675034587,p10247675018761,True.intro⟩ (by decide +kernel)

theorem span3201199 {m : ℕ} (lo : 3201199 ≤ m) (hi : m < 3201229) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201199
  · simpa only [same] using at3201199
  · exact False.elim (no_prime_in_gap (start:=3201200) (ds:=[2,3,2,37,2,5,2,3,2,11,2,13,2,3,2,5,2,47,2,3,2,43,2,29,2,3,2,83,2]) (by decide +kernel) (by omega) hi prime)

private def table3201229 : List Entry := [⟨2,2,5,10247867110417⟩,⟨3,6,4,10247867110427⟩,⟨11,9,7,10247867110249⟩,⟨27,13,9,10247867109079⟩,⟨2,4,13,10247867056151⟩,⟨3,14,6,10247867110003⟩,⟨11,15,10,10247867106817⟩,⟨27,19,3,10247867106283⟩]
private theorem at3201229 : Packed 3201229 :=
  packed_of_table table3201229 (by decide +kernel) ⟨p10247867110417,p10247867110427,p10247867110249,p10247867109079,p10247867056151,p10247867110003,p10247867106817,p10247867106283,True.intro⟩ (by decide +kernel)

theorem span3201229 {m : ℕ} (lo : 3201229 ≤ m) (hi : m < 3201251) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201229
  · simpa only [same] using at3201229
  · exact False.elim (no_prime_in_gap (start:=3201230) (ds:=[2,3,2,7,2,5,2,3,2,41,2,89,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201251 : List Entry := [⟨2,10,2,10248007964947⟩,⟨3,2,9,10248007963847⟩,⟨11,12,7,10248007964699⟩,⟨27,13,3,10248007964791⟩,⟨2,7,8,10248007964549⟩,⟨3,21,10,10248007951033⟩,⟨11,15,4,10248007964393⟩,⟨27,19,6,10248007960783⟩]
private theorem at3201251 : Packed 3201251 :=
  packed_of_table table3201251 (by decide +kernel) ⟨p10248007964947,p10248007963847,p10248007964699,p10248007964791,p10248007964549,p10248007951033,p10248007964393,p10248007960783,True.intro⟩ (by decide +kernel)

theorem span3201251 {m : ℕ} (lo : 3201251 ≤ m) (hi : m < 3201257) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201251
  · simpa only [same] using at3201251
  · exact False.elim (no_prime_in_gap (start:=3201252) (ds:=[2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201257 : List Entry := [⟨2,5,4,10248046380037⟩,⟨3,11,9,10248046378807⟩,⟨11,10,6,10248046379941⟩,⟨27,9,7,10248046379873⟩,⟨2,16,2,10248046379063⟩,⟨3,21,5,10248046369081⟩,⟨11,17,3,10248046378459⟩,⟨27,3,8,10248046379633⟩]
private theorem at3201257 : Packed 3201257 :=
  packed_of_table table3201257 (by decide +kernel) ⟨p10248046380037,p10248046378807,p10248046379941,p10248046379873,p10248046379063,p10248046369081,p10248046378459,p10248046379633,True.intro⟩ (by decide +kernel)

theorem span3201257 {m : ℕ} (lo : 3201257 ≤ m) (hi : m < 3201259) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201257
  · simpa only [same] using at3201257
  · exact False.elim (no_prime_in_gap (start:=3201258) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3201259 : List Entry := [⟨2,16,5,10248059184071⟩,⟨3,3,8,10248059184641⟩,⟨11,9,2,10248059185057⟩,⟨27,2,6,10248059185043⟩,⟨2,8,10,10248059182037⟩,⟨3,17,9,10248059182331⟩,⟨11,10,3,10248059185033⟩,⟨27,21,4,10248059174153⟩]
private theorem at3201259 : Packed 3201259 :=
  packed_of_table table3201259 (by decide +kernel) ⟨p10248059184071,p10248059184641,p10248059185057,p10248059185043,p10248059182037,p10248059182331,p10248059185033,p10248059174153,True.intro⟩ (by decide +kernel)

theorem span3201259 {m : ℕ} (lo : 3201259 ≤ m) (hi : m < 3201271) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201259
  · simpa only [same] using at3201259
  · exact False.elim (no_prime_in_gap (start:=3201260) (ds:=[2,3,2,13,2,5,2,3,2,73,2]) (by decide +kernel) (by omega) hi prime)

private def table3201271 : List Entry := [⟨2,2,5,10248136015417⟩,⟨3,17,9,10248136012691⟩,⟨11,9,10,10248136012393⟩,⟨27,18,2,10248136012883⟩,⟨2,7,8,10248136014989⟩,⟨3,19,6,10248136011199⟩,⟨11,20,3,10248136008683⟩,⟨27,5,12,10248135994727⟩]
private theorem at3201271 : Packed 3201271 :=
  packed_of_table table3201271 (by decide +kernel) ⟨p10248136015417,p10248136012691,p10248136012393,p10248136012883,p10248136014989,p10248136011199,p10248136008683,p10248135994727,True.intro⟩ (by decide +kernel)

theorem span3201271 {m : ℕ} (lo : 3201271 ≤ m) (hi : m < 3201293) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201271
  · simpa only [same] using at3201271
  · exact False.elim (no_prime_in_gap (start:=3201272) (ds:=[2,3,2,5,2,31,2,3,2,29,2,523,2,3,2,17,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201293 : List Entry := [⟨2,10,5,10248276871771⟩,⟨3,5,3,10248276871843⟩,⟨11,9,4,10248276871817⟩,⟨27,15,10,10248276868241⟩,⟨2,7,7,10248276871669⟩,⟨3,6,8,10248276871403⟩,⟨11,4,6,10248276871793⟩,⟨27,3,11,10248276863953⟩]
private theorem at3201293 : Packed 3201293 :=
  packed_of_table table3201293 (by decide +kernel) ⟨p10248276871771,p10248276871843,p10248276871817,p10248276868241,p10248276871669,p10248276871403,p10248276871793,p10248276863953,True.intro⟩ (by decide +kernel)

theorem span3201293 {m : ℕ} (lo : 3201293 ≤ m) (hi : m < 3201299) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201293
  · simpa only [same] using at3201293
  · exact False.elim (no_prime_in_gap (start:=3201294) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201299 : List Entry := [⟨2,7,4,10248315287381⟩,⟨3,9,2,10248315287369⟩,⟨11,17,3,10248315285811⟩,⟨27,13,6,10248315287131⟩,⟨2,2,11,10248315279481⟩,⟨3,19,9,10248315282067⟩,⟨11,18,7,10248315284659⟩,⟨27,21,10,10248315273457⟩]
private theorem at3201299 : Packed 3201299 :=
  packed_of_table table3201299 (by decide +kernel) ⟨p10248315287381,p10248315287369,p10248315285811,p10248315287131,p10248315279481,p10248315282067,p10248315284659,p10248315273457,True.intro⟩ (by decide +kernel)

theorem span3201299 {m : ℕ} (lo : 3201299 ≤ m) (hi : m < 3201349) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201299
  · simpa only [same] using at3201299
  · exact False.elim (no_prime_in_gap (start:=3201300) (ds:=[2,23,2,3,2,5,2,43,2,3,2,47,2,199,2,3,2,7,2,11,2,3,2,271,2,5,2,3,2,19,2,7,2,3,2,5,2,1279,2,3,2,11,2,103,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)

private def table3201349 : List Entry := [⟨2,2,4,10248635419793⟩,⟨3,7,3,10248635419787⟩,⟨11,9,2,10248635419777⟩,⟨27,13,6,10248635419531⟩,⟨2,11,8,10248635419273⟩,⟨3,3,11,10248635411881⟩,⟨11,18,5,10248635417203⟩,⟨27,15,10,10248635416193⟩]
private theorem at3201349 : Packed 3201349 :=
  packed_of_table table3201349 (by decide +kernel) ⟨p10248635419793,p10248635419787,p10248635419777,p10248635419531,p10248635419273,p10248635411881,p10248635417203,p10248635416193,True.intro⟩ (by decide +kernel)

theorem span3201349 {m : ℕ} (lo : 3201349 ≤ m) (hi : m < 3201361) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201349
  · simpa only [same] using at3201349
  · exact False.elim (no_prime_in_gap (start:=3201350) (ds:=[2,3,2,757,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3202000
