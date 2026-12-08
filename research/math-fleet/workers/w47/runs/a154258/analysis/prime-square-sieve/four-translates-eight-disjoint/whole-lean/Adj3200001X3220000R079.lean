import AdjacentEightKernel
import Adj3200001X3220000P270

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3211433 : List Entry := [⟨2,4,7,10313301913319⟩,⟨3,11,3,10313301913399⟩,⟨11,2,9,10313301912343⟩,⟨27,12,4,10313301913363⟩,⟨2,16,2,10313301912503⟩,⟨3,14,6,10313301913051⟩,⟨11,9,13,10313301859177⟩,⟨27,22,12,10313301875069⟩]
private theorem at3211433 : Packed 3211433 :=
  packed_of_table table3211433 (by decide +kernel) ⟨p10313301913319,p10313301913399,p10313301912343,p10313301913363,p10313301912503,p10313301913051,p10313301859177,p10313301875069,True.intro⟩ (by decide +kernel)

theorem span3211433 {m : ℕ} (lo : 3211433 ≤ m) (hi : m < 3211441) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211433
  · simpa only [same] using at3211433
  · exact False.elim (no_prime_in_gap (start:=3211434) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3211441 : List Entry := [⟨2,8,5,10313353296437⟩,⟨3,2,3,10313353296479⟩,⟨11,21,4,10313353285537⟩,⟨27,7,6,10313353296431⟩,⟨2,16,10,10313353292471⟩,⟨3,15,2,10313353295873⟩,⟨11,13,12,10313353275523⟩,⟨27,12,8,10313353295923⟩]
private theorem at3211441 : Packed 3211441 :=
  packed_of_table table3211441 (by decide +kernel) ⟨p10313353296437,p10313353296479,p10313353285537,p10313353296431,p10313353292471,p10313353295873,p10313353275523,p10313353295923,True.intro⟩ (by decide +kernel)

theorem span3211441 {m : ℕ} (lo : 3211441 ≤ m) (hi : m < 3211451) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211441
  · simpa only [same] using at3211441
  · exact False.elim (no_prime_in_gap (start:=3211442) (ds:=[2,3,2,5,2,1373,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211451 : List Entry := [⟨2,16,10,10313417521391⟩,⟨3,9,11,10313417517449⟩,⟨11,10,6,10313417525293⟩,⟨27,22,3,10313417507713⟩,⟨2,23,4,10313417496737⟩,⟨3,27,13,10313417274697⟩,⟨11,15,7,10313417524633⟩,⟨27,24,8,10313417478619⟩]
private theorem at3211451 : Packed 3211451 :=
  packed_of_table table3211451 (by decide +kernel) ⟨p10313417521391,p10313417517449,p10313417525293,p10313417507713,p10313417496737,p10313417274697,p10313417524633,p10313417478619,True.intro⟩ (by decide +kernel)

theorem span3211451 {m : ℕ} (lo : 3211451 ≤ m) (hi : m < 3211457) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211451
  · simpa only [same] using at3211451
  · exact False.elim (no_prime_in_gap (start:=3211452) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211457 : List Entry := [⟨2,10,5,10313456062771⟩,⟨3,11,6,10313456062699⟩,⟨11,12,10,10313456059691⟩,⟨27,15,7,10313456062097⟩,⟨2,2,16,10313455088681⟩,⟨3,13,9,10313456061463⟩,⟨11,20,3,10313456056091⟩,⟨27,21,8,10313456051489⟩]
private theorem at3211457 : Packed 3211457 :=
  packed_of_table table3211457 (by decide +kernel) ⟨p10313456062771,p10313456062699,p10313456059691,p10313456062097,p10313455088681,p10313456061463,p10313456056091,p10313456051489,True.intro⟩ (by decide +kernel)

theorem span3211457 {m : ℕ} (lo : 3211457 ≤ m) (hi : m < 3211459) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211457
  · simpa only [same] using at3211457
  · exact False.elim (no_prime_in_gap (start:=3211458) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3211459 : List Entry := [⟨2,7,4,10313468908661⟩,⟨3,2,6,10313468908619⟩,⟨11,6,8,10313468908243⟩,⟨27,13,12,10313468887739⟩,⟨2,10,10,10313468905603⟩,⟨3,18,11,10313468898179⟩,⟨11,16,3,10313468907701⟩,⟨27,21,13,10313468843473⟩]
private theorem at3211459 : Packed 3211459 :=
  packed_of_table table3211459 (by decide +kernel) ⟨p10313468908661,p10313468908619,p10313468908243,p10313468887739,p10313468905603,p10313468898179,p10313468907701,p10313468843473,True.intro⟩ (by decide +kernel)

theorem span3211459 {m : ℕ} (lo : 3211459 ≤ m) (hi : m < 3211469) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211459
  · simpa only [same] using at3211459
  · exact False.elim (no_prime_in_gap (start:=3211460) (ds:=[2,3,2,47,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211469 : List Entry := [⟨2,2,4,10313533137953⟩,⟨3,19,6,10313533133719⟩,⟨11,9,7,10313533137769⟩,⟨27,6,8,10313533137539⟩,⟨2,16,10,10313533133951⟩,⟨3,23,3,10313533109303⟩,⟨11,15,5,10313533137337⟩,⟨27,11,9,10313533136743⟩]
private theorem at3211469 : Packed 3211469 :=
  packed_of_table table3211469 (by decide +kernel) ⟨p10313533137953,p10313533133719,p10313533137769,p10313533137539,p10313533133951,p10313533109303,p10313533137337,p10313533136743,True.intro⟩ (by decide +kernel)

theorem span3211469 {m : ℕ} (lo : 3211469 ≤ m) (hi : m < 3211499) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211469
  · simpa only [same] using at3211469
  · exact False.elim (no_prime_in_gap (start:=3211470) (ds:=[2,883,2,3,2,5,2,587,2,3,2,7,2,11,2,3,2,17,2,29,2,3,2,263,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211499 : List Entry := [⟨2,10,5,10313725826923⟩,⟨3,9,2,10313725826969⟩,⟨11,6,8,10313725826563⟩,⟨27,14,3,10313725826647⟩,⟨2,2,11,10313725819081⟩,⟨3,19,6,10313725822759⟩,⟨11,16,9,10313725824869⟩,⟨27,15,10,10313725823393⟩]
private theorem at3211499 : Packed 3211499 :=
  packed_of_table table3211499 (by decide +kernel) ⟨p10313725826923,p10313725826969,p10313725826563,p10313725826647,p10313725819081,p10313725822759,p10313725824869,p10313725823393,True.intro⟩ (by decide +kernel)

theorem span3211499 {m : ℕ} (lo : 3211499 ≤ m) (hi : m < 3211501) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211499
  · simpa only [same] using at3211499
  · exact False.elim (no_prime_in_gap (start:=3211500) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3211501 : List Entry := [⟨2,5,4,10313738672989⟩,⟨3,7,6,10313738672927⟩,⟨11,15,7,10313738672233⟩,⟨27,13,3,10313738672791⟩,⟨2,8,5,10313738672957⟩,⟨3,3,10,10313738669977⟩,⟨11,9,11,10313738665057⟩,⟨27,6,13,10313738618731⟩]
private theorem at3211501 : Packed 3211501 :=
  packed_of_table table3211501 (by decide +kernel) ⟨p10313738672989,p10313738672927,p10313738672233,p10313738672791,p10313738672957,p10313738669977,p10313738665057,p10313738618731,True.intro⟩ (by decide +kernel)

theorem span3211501 {m : ℕ} (lo : 3211501 ≤ m) (hi : m < 3211517) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211501
  · simpa only [same] using at3211501
  · exact False.elim (no_prime_in_gap (start:=3211502) (ds:=[2,3,2,5,2,13,2,3,2,67,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211517 : List Entry := [⟨2,11,8,10313841440761⟩,⟨3,10,6,10313841441173⟩,⟨11,2,9,10313841440143⟩,⟨27,3,10,10313841438289⟩,⟨2,16,2,10313841440303⟩,⟨3,22,3,10313841423577⟩,⟨11,18,7,10313841438547⟩,⟨27,15,13,10313841386417⟩]
private theorem at3211517 : Packed 3211517 :=
  packed_of_table table3211517 (by decide +kernel) ⟨p10313841440761,p10313841441173,p10313841440143,p10313841438289,p10313841440303,p10313841423577,p10313841438547,p10313841386417,True.intro⟩ (by decide +kernel)

theorem span3211517 {m : ℕ} (lo : 3211517 ≤ m) (hi : m < 3211529) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211517
  · simpa only [same] using at3211517
  · exact False.elim (no_prime_in_gap (start:=3211518) (ds:=[2,83,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211529 : List Entry := [⟨2,4,2,10313918517839⟩,⟨3,11,3,10313918517751⟩,⟨11,10,6,10313918517733⟩,⟨27,15,11,10313918509337⟩,⟨2,5,4,10313918517829⟩,⟨3,3,7,10313918517673⟩,⟨11,18,8,10313918514827⟩,⟨27,8,12,10313918497111⟩]
private theorem at3211529 : Packed 3211529 :=
  packed_of_table table3211529 (by decide +kernel) ⟨p10313918517839,p10313918517751,p10313918517733,p10313918509337,p10313918517829,p10313918517673,p10313918514827,p10313918497111,True.intro⟩ (by decide +kernel)

theorem span3211529 {m : ℕ} (lo : 3211529 ≤ m) (hi : m < 3211531) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211529
  · simpa only [same] using at3211529
  · exact False.elim (no_prime_in_gap (start:=3211530) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
