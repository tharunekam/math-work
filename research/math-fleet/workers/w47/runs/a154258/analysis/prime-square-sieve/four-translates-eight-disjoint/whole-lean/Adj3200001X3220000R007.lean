import AdjacentEightKernel
import Adj3200001X3220000P210

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3200909 : List Entry := [⟨2,7,7,10245818426101⟩,⟨3,14,3,10245818425903⟩,⟨11,12,2,10245818426147⟩,⟨27,15,5,10245818425673⟩,⟨2,17,10,10245818421661⟩,⟨3,3,8,10245818425841⟩,⟨11,18,4,10245818423699⟩,⟨27,2,9,10245818425151⟩]
private theorem at3200909 : Packed 3200909 :=
  packed_of_table table3200909 (by decide +kernel) ⟨p10245818426101,p10245818425903,p10245818426147,p10245818425673,p10245818421661,p10245818425841,p10245818423699,p10245818425151,True.intro⟩ (by decide +kernel)

theorem span3200909 {m : ℕ} (lo : 3200909 ≤ m) (hi : m < 3200917) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200909
  · simpa only [same] using at3200909
  · exact False.elim (no_prime_in_gap (start:=3200910) (ds:=[2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3200917 : List Entry := [⟨2,10,7,10245869640667⟩,⟨3,9,2,10245869640857⟩,⟨11,4,6,10245869640833⟩,⟨27,11,3,10245869640823⟩,⟨2,7,8,10245869640437⟩,⟨3,15,5,10245869640257⟩,⟨11,12,13,10245869586467⟩,⟨27,13,9,10245869639527⟩]
private theorem at3200917 : Packed 3200917 :=
  packed_of_table table3200917 (by decide +kernel) ⟨p10245869640667,p10245869640857,p10245869640833,p10245869640823,p10245869640437,p10245869640257,p10245869586467,p10245869639527,True.intro⟩ (by decide +kernel)

theorem span3200917 {m : ℕ} (lo : 3200917 ≤ m) (hi : m < 3200929) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200917
  · simpa only [same] using at3200917
  · exact False.elim (no_prime_in_gap (start:=3200918) (ds:=[2,3,2,449,2,11,2,3,2,59,2]) (by decide +kernel) (by omega) hi prime)

private def table3200929 : List Entry := [⟨2,2,10,10245946460017⟩,⟨3,6,7,10245946462867⟩,⟨11,12,5,10245946462883⟩,⟨27,9,2,10245946463033⟩,⟨2,7,13,10245946408741⟩,⟨3,3,8,10245946462601⟩,⟨11,4,9,10245946461893⟩,⟨27,14,6,10245946462627⟩]
private theorem at3200929 : Packed 3200929 :=
  packed_of_table table3200929 (by decide +kernel) ⟨p10245946460017,p10245946462867,p10245946462883,p10245946463033,p10245946408741,p10245946462601,p10245946461893,p10245946462627,True.intro⟩ (by decide +kernel)

theorem span3200929 {m : ℕ} (lo : 3200929 ≤ m) (hi : m < 3200941) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200929
  · simpa only [same] using at3200929
  · exact False.elim (no_prime_in_gap (start:=3200930) (ds:=[2,3,2,23,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3200941 : List Entry := [⟨2,8,5,10246023285437⟩,⟨3,13,3,10246023285247⟩,⟨11,10,6,10246023285373⟩,⟨27,6,8,10246023285059⟩,⟨2,20,7,10246023278549⟩,⟨3,18,11,10246023274979⟩,⟨11,21,4,10246023274537⟩,⟨27,5,9,10246023284347⟩]
private theorem at3200941 : Packed 3200941 :=
  packed_of_table table3200941 (by decide +kernel) ⟨p10246023285437,p10246023285247,p10246023285373,p10246023285059,p10246023278549,p10246023274979,p10246023274537,p10246023284347,True.intro⟩ (by decide +kernel)

theorem span3200941 {m : ℕ} (lo : 3200941 ≤ m) (hi : m < 3200971) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200941
  · simpa only [same] using at3200941
  · exact False.elim (no_prime_in_gap (start:=3200942) (ds:=[2,3,2,5,2,17,2,3,2,13,2,7,2,3,2,1709,2,1453,2,3,2,43,2,5,2,3,2,191,2]) (by decide +kernel) (by omega) hi prime)

private def table3200971 : List Entry := [⟨2,19,8,10246215338221⟩,⟨3,6,4,10246215342827⟩,⟨11,15,2,10246215342241⟩,⟨27,13,3,10246215342631⟩,⟨2,23,10,10246215311161⟩,⟨3,11,12,10246215322019⟩,⟨11,10,9,10246215341641⟩,⟨27,14,6,10246215342427⟩]
private theorem at3200971 : Packed 3200971 :=
  packed_of_table table3200971 (by decide +kernel) ⟨p10246215338221,p10246215342827,p10246215342241,p10246215342631,p10246215311161,p10246215322019,p10246215341641,p10246215342427,True.intro⟩ (by decide +kernel)

theorem span3200971 {m : ℕ} (lo : 3200971 ≤ m) (hi : m < 3200983) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200971
  · simpa only [same] using at3200971
  · exact False.elim (no_prime_in_gap (start:=3200972) (ds:=[2,3,2,5,2,13,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3200983 : List Entry := [⟨2,10,7,10246292166067⟩,⟨3,11,6,10246292166139⟩,⟨11,15,2,10246292165689⟩,⟨27,21,14,10246292013241⟩,⟨2,20,13,10246292105237⟩,⟨3,13,9,10246292164903⟩,⟨11,16,3,10246292165309⟩,⟨27,27,10,10246291966873⟩]
private theorem at3200983 : Packed 3200983 :=
  packed_of_table table3200983 (by decide +kernel) ⟨p10246292166067,p10246292166139,p10246292165689,p10246292013241,p10246292105237,p10246292164903,p10246292165309,p10246291966873,True.intro⟩ (by decide +kernel)

theorem span3200983 {m : ℕ} (lo : 3200983 ≤ m) (hi : m < 3200999) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200983
  · simpa only [same] using at3200983
  · exact False.elim (no_prime_in_gap (start:=3200984) (ds:=[2,3,2,19,2,11,2,3,2,41,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200999 : List Entry := [⟨2,22,4,10246394580283⟩,⟨3,3,7,10246394597833⟩,⟨11,9,5,10246394597953⟩,⟨27,2,9,10246394596871⟩,⟨2,4,13,10246394543711⟩,⟨3,21,11,10246394579137⟩,⟨11,23,3,10246394569351⟩,⟨27,15,10,10246394594393⟩]
private theorem at3200999 : Packed 3200999 :=
  packed_of_table table3200999 (by decide +kernel) ⟨p10246394580283,p10246394597833,p10246394597953,p10246394596871,p10246394543711,p10246394579137,p10246394569351,p10246394594393,True.intro⟩ (by decide +kernel)

theorem span3200999 {m : ℕ} (lo : 3200999 ≤ m) (hi : m < 3201007) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200999
  · simpa only [same] using at3200999
  · exact False.elim (no_prime_in_gap (start:=3201000) (ds:=[2,79,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3201007 : List Entry := [⟨2,10,5,10246445813971⟩,⟨3,11,6,10246445813899⟩,⟨11,7,9,10246445812891⟩,⟨27,15,7,10246445813297⟩,⟨2,4,11,10246445806127⟩,⟨3,14,3,10246445813671⟩,⟨11,9,10,10246445811001⟩,⟨27,18,2,10246445811491⟩]
private theorem at3201007 : Packed 3201007 :=
  packed_of_table table3201007 (by decide +kernel) ⟨p10246445813971,p10246445813899,p10246445812891,p10246445813297,p10246445806127,p10246445813671,p10246445811001,p10246445811491,True.intro⟩ (by decide +kernel)

theorem span3201007 {m : ℕ} (lo : 3201007 ≤ m) (hi : m < 3201043) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201007
  · simpa only [same] using at3201007
  · exact False.elim (no_prime_in_gap (start:=3201008) (ds:=[2,3,2,11,2,283,2,3,2,811,2,173,2,3,2,7,2,5,2,3,2,13,2,139,2,3,2,5,2,7,2,3,2,53,2]) (by decide +kernel) (by omega) hi prime)

private def table3201043 : List Entry := [⟨2,16,2,10246676286863⟩,⟨3,12,4,10246676287699⟩,⟨11,3,8,10246676287417⟩,⟨27,10,3,10246676287817⟩,⟨2,26,10,10246676163433⟩,⟨3,18,5,10246676285243⟩,⟨11,2,9,10246676286703⟩,⟨27,5,6,10246676287807⟩]
private theorem at3201043 : Packed 3201043 :=
  packed_of_table table3201043 (by decide +kernel) ⟨p10246676286863,p10246676287699,p10246676287417,p10246676287817,p10246676163433,p10246676285243,p10246676286703,p10246676287807,True.intro⟩ (by decide +kernel)

theorem span3201043 {m : ℕ} (lo : 3201043 ≤ m) (hi : m < 3201047) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201043
  · simpa only [same] using at3201043
  · exact False.elim (no_prime_in_gap (start:=3201044) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201047 : List Entry := [⟨2,8,7,10246701896021⟩,⟨3,5,3,10246701896203⟩,⟨11,12,5,10246701896051⟩,⟨27,13,6,10246701895939⟩,⟨2,17,10,10246701891589⟩,⟨3,7,9,10246701895043⟩,⟨11,14,12,10246701875107⟩,⟨27,21,4,10246701885281⟩]
private theorem at3201047 : Packed 3201047 :=
  packed_of_table table3201047 (by decide +kernel) ⟨p10246701896021,p10246701896203,p10246701896051,p10246701895939,p10246701891589,p10246701895043,p10246701875107,p10246701885281,True.intro⟩ (by decide +kernel)

theorem span3201047 {m : ℕ} (lo : 3201047 ≤ m) (hi : m < 3201067) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201047
  · simpa only [same] using at3201047
  · exact False.elim (no_prime_in_gap (start:=3201048) (ds:=[2,17,2,3,2,197,2,5,2,3,2,67,2,83,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
