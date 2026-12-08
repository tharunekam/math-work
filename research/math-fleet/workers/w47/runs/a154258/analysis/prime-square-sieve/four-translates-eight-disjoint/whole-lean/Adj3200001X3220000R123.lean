import AdjacentEightKernel
import Adj3200001X3220000P306
import Adj3200001X3220000P307

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3217939 : List Entry := [⟨2,7,4,10355131407701⟩,⟨3,3,5,10355131407697⟩,⟨11,8,3,10355131407707⟩,⟨27,10,9,10355131406537⟩,⟨2,2,10,10355131404697⟩,⟨3,9,2,10355131407689⟩,⟨11,18,11,10355131397227⟩,⟨27,11,12,10355131386923⟩]
private theorem at3217939 : Packed 3217939 :=
  packed_of_table table3217939 (by decide +kernel) ⟨p10355131407701,p10355131407697,p10355131407707,p10355131406537,p10355131404697,p10355131407689,p10355131397227,p10355131386923,True.intro⟩ (by decide +kernel)

theorem span3217939 {m : ℕ} (lo : 3217939 ≤ m) (hi : m < 3217969) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217939
  · simpa only [same] using at3217939
  · exact False.elim (no_prime_in_gap (start:=3217940) (ds:=[2,3,2,67,2,5,2,3,2,7,2,11,2,3,2,5,2,1187,2,3,2,101,2,7,2,3,2,41,2]) (by decide +kernel) (by omega) hi prime)

private def table3217969 : List Entry := [⟨2,5,4,10355324484949⟩,⟨3,11,6,10355324484811⟩,⟨11,16,3,10355324483981⟩,⟨27,9,5,10355324484929⟩,⟨2,17,10,10355324480341⟩,⟨3,15,2,10355324484353⟩,⟨11,4,9,10355324483813⟩,⟨27,6,8,10355324484539⟩]
private theorem at3217969 : Packed 3217969 :=
  packed_of_table table3217969 (by decide +kernel) ⟨p10355324484949,p10355324484811,p10355324483981,p10355324484929,p10355324480341,p10355324484353,p10355324483813,p10355324484539,True.intro⟩ (by decide +kernel)

theorem span3217969 {m : ℕ} (lo : 3217969 ≤ m) (hi : m < 3217979) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217969
  · simpa only [same] using at3217969
  · exact False.elim (no_prime_in_gap (start:=3217970) (ds:=[2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217979 : List Entry := [⟨2,4,2,10355388844439⟩,⟨3,2,9,10355388843287⟩,⟨11,20,6,10355388837623⟩,⟨27,18,10,10355388838859⟩,⟨2,13,8,10355388843769⟩,⟨3,19,3,10355388840259⟩,⟨11,24,11,10355388790163⟩,⟨27,5,12,10355388823727⟩]
private theorem at3217979 : Packed 3217979 :=
  packed_of_table table3217979 (by decide +kernel) ⟨p10355388844439,p10355388843287,p10355388837623,p10355388838859,p10355388843769,p10355388840259,p10355388790163,p10355388823727,True.intro⟩ (by decide +kernel)

theorem span3217979 {m : ℕ} (lo : 3217979 ≤ m) (hi : m < 3217997) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217979
  · simpa only [same] using at3217979
  · exact False.elim (no_prime_in_gap (start:=3217980) (ds:=[2,13,2,3,2,5,2,691,2,3,2,7,2,83,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3217997 : List Entry := [⟨2,4,2,10355504692007⟩,⟨3,9,5,10355504691953⟩,⟨11,3,8,10355504691577⟩,⟨27,18,11,10355504681531⟩,⟨2,13,4,10355504691769⟩,⟨3,17,6,10355504690351⟩,⟨11,16,3,10355504691029⟩,⟨27,21,7,10355504680921⟩]
private theorem at3217997 : Packed 3217997 :=
  packed_of_table table3217997 (by decide +kernel) ⟨p10355504692007,p10355504691953,p10355504691577,p10355504681531,p10355504691769,p10355504690351,p10355504691029,p10355504680921,True.intro⟩ (by decide +kernel)

theorem span3217997 {m : ℕ} (lo : 3217997 ≤ m) (hi : m < 3218003) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3217997
  · simpa only [same] using at3217997
  · exact False.elim (no_prime_in_gap (start:=3217998) (ds:=[2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218003 : List Entry := [⟨2,10,7,10355543307787⟩,⟨3,6,8,10355543307563⟩,⟨11,18,10,10355543302411⟩,⟨27,2,6,10355543307971⟩,⟨2,23,5,10355543279329⟩,⟨3,13,9,10355543306623⟩,⟨11,15,11,10355543299489⟩,⟨27,21,13,10355543242801⟩]
private theorem at3218003 : Packed 3218003 :=
  packed_of_table table3218003 (by decide +kernel) ⟨p10355543307787,p10355543307563,p10355543302411,p10355543307971,p10355543279329,p10355543306623,p10355543299489,p10355543242801,True.intro⟩ (by decide +kernel)

theorem span3218003 {m : ℕ} (lo : 3218003 ≤ m) (hi : m < 3218009) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218003
  · simpa only [same] using at3218003
  · exact False.elim (no_prime_in_gap (start:=3218004) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218009 : List Entry := [⟨2,10,8,10355581923587⟩,⟨3,9,2,10355581924049⟩,⟨11,8,6,10355581924007⟩,⟨27,13,3,10355581923871⟩,⟨2,20,5,10355581917293⟩,⟨3,17,9,10355581921331⟩,⟨11,12,7,10355581923779⟩,⟨27,18,11,10355581913603⟩]
private theorem at3218009 : Packed 3218009 :=
  packed_of_table table3218009 (by decide +kernel) ⟨p10355581923587,p10355581924049,p10355581924007,p10355581923871,p10355581917293,p10355581921331,p10355581923779,p10355581913603,True.intro⟩ (by decide +kernel)

theorem span3218009 {m : ℕ} (lo : 3218009 ≤ m) (hi : m < 3218027) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218009
  · simpa only [same] using at3218009
  · exact False.elim (no_prime_in_gap (start:=3218010) (ds:=[2,19,2,3,2,5,2,11,2,3,2,1163,2,1153,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218027 : List Entry := [⟨2,7,4,10355697772709⟩,⟨3,10,6,10355697772613⟩,⟨11,6,8,10355697772291⟩,⟨27,19,3,10355697768571⟩,⟨2,4,5,10355697772703⟩,⟨3,9,11,10355697764777⟩,⟨11,23,9,10355697742927⟩,⟨27,15,13,10355697717857⟩]
private theorem at3218027 : Packed 3218027 :=
  packed_of_table table3218027 (by decide +kernel) ⟨p10355697772709,p10355697772613,p10355697772291,p10355697768571,p10355697772703,p10355697764777,p10355697742927,p10355697717857,True.intro⟩ (by decide +kernel)

theorem span3218027 {m : ℕ} (lo : 3218027 ≤ m) (hi : m < 3218041) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218027
  · simpa only [same] using at3218027
  · exact False.elim (no_prime_in_gap (start:=3218028) (ds:=[2,103,2,3,2,7,2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3218041 : List Entry := [⟨2,4,7,10355787877511⟩,⟨3,6,4,10355787877667⟩,⟨11,15,2,10355787877081⟩,⟨27,17,3,10355787876107⟩,⟨2,10,8,10355787877187⟩,⟨3,11,6,10355787877531⟩,⟨11,7,9,10355787876523⟩,⟨27,18,5,10355787875099⟩]
private theorem at3218041 : Packed 3218041 :=
  packed_of_table table3218041 (by decide +kernel) ⟨p10355787877511,p10355787877667,p10355787877081,p10355787876107,p10355787877187,p10355787877531,p10355787876523,p10355787875099,True.intro⟩ (by decide +kernel)

theorem span3218041 {m : ℕ} (lo : 3218041 ≤ m) (hi : m < 3218057) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218041
  · simpa only [same] using at3218041
  · exact False.elim (no_prime_in_gap (start:=3218042) (ds:=[2,3,2,5,2,7,2,3,2,499,2,127,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218057 : List Entry := [⟨2,7,7,10355890855069⟩,⟨3,5,6,10355890855183⟩,⟨11,9,5,10355890855201⟩,⟨27,13,3,10355890855039⟩,⟨2,2,8,10355890854809⟩,⟨3,21,4,10355890844297⟩,⟨11,15,2,10355890854649⟩,⟨27,6,14,10355890713139⟩]
private theorem at3218057 : Packed 3218057 :=
  packed_of_table table3218057 (by decide +kernel) ⟨p10355890855069,p10355890855183,p10355890855201,p10355890855039,p10355890854809,p10355890844297,p10355890854649,p10355890713139,True.intro⟩ (by decide +kernel)

theorem span3218057 {m : ℕ} (lo : 3218057 ≤ m) (hi : m < 3218063) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218057
  · simpa only [same] using at3218057
  · exact False.elim (no_prime_in_gap (start:=3218058) (ds:=[2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218063 : List Entry := [⟨2,17,8,10355929469933⟩,⟨3,6,5,10355929471939⟩,⟨11,5,12,10355929451239⟩,⟨27,2,9,10355929470839⟩,⟨2,4,10,10355929468943⟩,⟨3,19,3,10355929467787⟩,⟨11,15,14,10355929329241⟩,⟨27,3,11,10355929464073⟩]
private theorem at3218063 : Packed 3218063 :=
  packed_of_table table3218063 (by decide +kernel) ⟨p10355929469933,p10355929471939,p10355929451239,p10355929470839,p10355929468943,p10355929467787,p10355929329241,p10355929464073,True.intro⟩ (by decide +kernel)

theorem span3218063 {m : ℕ} (lo : 3218063 ≤ m) (hi : m < 3218069) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218063
  · simpa only [same] using at3218063
  · exact False.elim (no_prime_in_gap (start:=3218064) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
