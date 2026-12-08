import AdjacentEightKernel
import Adj3200001X3220000P315

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3219457 : List Entry := [⟨2,11,4,10364903374753⟩,⟨3,5,6,10364903374783⟩,⟨11,14,12,10364903353747⟩,⟨27,2,9,10364903373719⟩,⟨2,10,7,10364903374627⟩,⟨3,3,11,10364903366929⟩,⟨11,9,13,10364903320537⟩,⟨27,18,10,10364903369267⟩]
private theorem at3219457 : Packed 3219457 :=
  packed_of_table table3219457 (by decide +kernel) ⟨p10364903374753,p10364903374783,p10364903353747,p10364903373719,p10364903374627,p10364903366929,p10364903320537,p10364903369267,True.intro⟩ (by decide +kernel)

theorem span3219457 {m : ℕ} (lo : 3219457 ≤ m) (hi : m < 3219473) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219457
  · simpa only [same] using at3219457
  · exact False.elim (no_prime_in_gap (start:=3219458) (ds:=[2,3,2,7,2,13,2,3,2,877,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219473 : List Entry := [⟨2,10,5,10365006397651⟩,⟨3,2,3,10365006397727⟩,⟨11,18,7,10365006394987⟩,⟨27,21,2,10365006386809⟩,⟨2,13,4,10365006397489⟩,⟨3,6,8,10365006397283⟩,⟨11,20,9,10365006389819⟩,⟨27,4,12,10365006377017⟩]
private theorem at3219473 : Packed 3219473 :=
  packed_of_table table3219473 (by decide +kernel) ⟨p10365006397651,p10365006397727,p10365006394987,p10365006386809,p10365006397489,p10365006397283,p10365006389819,p10365006377017,True.intro⟩ (by decide +kernel)

theorem span3219473 {m : ℕ} (lo : 3219473 ≤ m) (hi : m < 3219479) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219473
  · simpa only [same] using at3219473
  · exact False.elim (no_prime_in_gap (start:=3219474) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219479 : List Entry := [⟨2,2,7,10365045031273⟩,⟨3,9,2,10365045031409⟩,⟨11,15,4,10365045030833⟩,⟨27,19,9,10365045026131⟩,⟨2,7,13,10365044977141⟩,⟨3,11,6,10365045031291⟩,⟨11,20,3,10365045024683⟩,⟨27,18,10,10365045025859⟩]
private theorem at3219479 : Packed 3219479 :=
  packed_of_table table3219479 (by decide +kernel) ⟨p10365045031273,p10365045031409,p10365045030833,p10365045026131,p10365044977141,p10365045031291,p10365045024683,p10365045025859,True.intro⟩ (by decide +kernel)

theorem span3219479 {m : ℕ} (lo : 3219479 ≤ m) (hi : m < 3219497) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219479
  · simpa only [same] using at3219479
  · exact False.elim (no_prime_in_gap (start:=3219480) (ds:=[2,37,2,3,2,5,2,79,2,3,2,11,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219497 : List Entry := [⟨2,8,2,10365160932989⟩,⟨3,5,3,10365160933003⟩,⟨11,7,6,10365160932943⟩,⟨27,3,10,10365160930009⟩,⟨2,11,4,10365160932913⟩,⟨3,9,7,10365160932809⟩,⟨11,2,9,10365160931863⟩,⟨27,21,11,10365160914169⟩]
private theorem at3219497 : Packed 3219497 :=
  packed_of_table table3219497 (by decide +kernel) ⟨p10365160932989,p10365160933003,p10365160932943,p10365160930009,p10365160932913,p10365160932809,p10365160931863,p10365160914169,True.intro⟩ (by decide +kernel)

theorem span3219497 {m : ℕ} (lo : 3219497 ≤ m) (hi : m < 3219499) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219497
  · simpa only [same] using at3219497
  · exact False.elim (no_prime_in_gap (start:=3219498) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3219499 : List Entry := [⟨2,10,2,10365173810947⟩,⟨3,6,4,10365173810987⟩,⟨11,16,3,10365173810021⟩,⟨27,14,6,10365173810587⟩,⟨2,2,10,10365173807977⟩,⟨3,11,9,10365173809759⟩,⟨11,18,8,10365173807987⟩,⟨27,3,13,10365173756737⟩]
private theorem at3219499 : Packed 3219499 :=
  packed_of_table table3219499 (by decide +kernel) ⟨p10365173810947,p10365173810987,p10365173810021,p10365173810587,p10365173807977,p10365173809759,p10365173807987,p10365173756737,True.intro⟩ (by decide +kernel)

theorem span3219499 {m : ℕ} (lo : 3219499 ≤ m) (hi : m < 3219529) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219499
  · simpa only [same] using at3219499
  · exact False.elim (no_prime_in_gap (start:=3219500) (ds:=[2,3,2,7,2,5,2,3,2,307,2,17,2,3,2,5,2,7,2,3,2,757,2,107,2,3,2,97,2]) (by decide +kernel) (by omega) hi prime)

private def table3219529 : List Entry := [⟨2,5,4,10365366981829⟩,⟨3,3,5,10365366981817⟩,⟨11,16,3,10365366980861⟩,⟨27,17,6,10365366980207⟩,⟨2,2,8,10365366981401⟩,⟨3,9,11,10365366973889⟩,⟨11,4,9,10365366980693⟩,⟨27,21,7,10365366970753⟩]
private theorem at3219529 : Packed 3219529 :=
  packed_of_table table3219529 (by decide +kernel) ⟨p10365366981829,p10365366981817,p10365366980861,p10365366980207,p10365366981401,p10365366973889,p10365366980693,p10365366970753,True.intro⟩ (by decide +kernel)

theorem span3219529 {m : ℕ} (lo : 3219529 ≤ m) (hi : m < 3219553) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219529
  · simpa only [same] using at3219529
  · exact False.elim (no_prime_in_gap (start:=3219530) (ds:=[2,3,2,109,2,5,2,3,2,43,2,13,2,3,2,5,2,47,2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private def table3219553 : List Entry := [⟨2,20,5,10365521513021⟩,⟨3,5,3,10365521519803⟩,⟨11,3,8,10365521519377⟩,⟨27,6,10,10365521516803⟩,⟨2,2,14,10365521377681⟩,⟨3,10,9,10365521518601⟩,⟨11,24,2,10365521473451⟩,⟨27,21,11,10365521500969⟩]
private theorem at3219553 : Packed 3219553 :=
  packed_of_table table3219553 (by decide +kernel) ⟨p10365521513021,p10365521519803,p10365521519377,p10365521516803,p10365521377681,p10365521518601,p10365521473451,p10365521500969,True.intro⟩ (by decide +kernel)

theorem span3219553 {m : ℕ} (lo : 3219553 ≤ m) (hi : m < 3219583) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219553
  · simpa only [same] using at3219553
  · exact False.elim (no_prime_in_gap (start:=3219554) (ds:=[2,3,2,11,2,7,2,3,2,23,2,5,2,3,2,19,2,59,2,3,2,5,2,101,2,3,2,1579,2]) (by decide +kernel) (by omega) hi prime)

private def table3219583 : List Entry := [⟨2,10,4,10365714693827⟩,⟨3,5,6,10365714693823⟩,⟨11,3,8,10365714693457⟩,⟨27,15,5,10365714693281⟩,⟨2,4,11,10365714685967⟩,⟨3,2,15,10365714321791⟩,⟨11,17,3,10365714692299⟩,⟨27,8,12,10365714673159⟩]
private theorem at3219583 : Packed 3219583 :=
  packed_of_table table3219583 (by decide +kernel) ⟨p10365714693827,p10365714693823,p10365714693457,p10365714693281,p10365714685967,p10365714321791,p10365714692299,p10365714673159,True.intro⟩ (by decide +kernel)

theorem span3219583 {m : ℕ} (lo : 3219583 ≤ m) (hi : m < 3219589) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219583
  · simpa only [same] using at3219583
  · exact False.elim (no_prime_in_gap (start:=3219584) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3219589 : List Entry := [⟨2,2,4,10365753328913⟩,⟨3,11,3,10365753328831⟩,⟨11,23,9,10365753299119⟩,⟨27,6,7,10365753328771⟩,⟨2,20,10,10365753319133⟩,⟨3,17,6,10365753327263⟩,⟨11,18,13,10365753272059⟩,⟨27,12,8,10365753328363⟩]
private theorem at3219589 : Packed 3219589 :=
  packed_of_table table3219589 (by decide +kernel) ⟨p10365753328913,p10365753328831,p10365753299119,p10365753328771,p10365753319133,p10365753327263,p10365753272059,p10365753328363,True.intro⟩ (by decide +kernel)

theorem span3219589 {m : ℕ} (lo : 3219589 ≤ m) (hi : m < 3219631) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219589
  · simpa only [same] using at3219589
  · exact False.elim (no_prime_in_gap (start:=3219590) (ds:=[2,3,2,13,2,5,2,3,2,157,2,7,2,3,2,5,2,19,2,3,2,1601,2,17,2,3,2,787,2,13,2,3,2,11,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3219631 : List Entry := [⟨2,13,8,10366023775489⟩,⟨3,2,6,10366023776099⟩,⟨11,9,7,10366023775969⟩,⟨27,11,9,10366023774943⟩,⟨2,17,5,10366023774541⟩,⟨3,12,4,10366023776011⟩,⟨11,16,3,10366023775181⟩,⟨27,18,11,10366023765683⟩]
private theorem at3219631 : Packed 3219631 :=
  packed_of_table table3219631 (by decide +kernel) ⟨p10366023775489,p10366023776099,p10366023775969,p10366023774943,p10366023774541,p10366023776011,p10366023775181,p10366023765683,True.intro⟩ (by decide +kernel)

theorem span3219631 {m : ℕ} (lo : 3219631 ≤ m) (hi : m < 3219659) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219631
  · simpa only [same] using at3219631
  · exact False.elim (no_prime_in_gap (start:=3219632) (ds:=[2,3,2,5,2,71,2,3,2,47,2,7,2,3,2,17,2,211,2,3,2,83,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
