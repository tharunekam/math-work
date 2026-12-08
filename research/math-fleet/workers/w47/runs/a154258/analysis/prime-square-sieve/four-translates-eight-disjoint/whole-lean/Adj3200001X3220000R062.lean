import AdjacentEightKernel
import Adj3200001X3220000P255
import Adj3200001X3220000P256

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3208957 : List Entry := [⟨2,2,4,10297405027841⟩,⟨3,5,3,10297405027843⟩,⟨11,12,5,10297405027691⟩,⟨27,7,6,10297405027799⟩,⟨2,10,7,10297405027627⟩,⟨3,3,8,10297405027409⟩,⟨11,20,9,10297405019939⟩,⟨27,6,10,10297405024843⟩]
private theorem at3208957 : Packed 3208957 :=
  packed_of_table table3208957 (by decide +kernel) ⟨p10297405027841,p10297405027843,p10297405027691,p10297405027799,p10297405027627,p10297405027409,p10297405019939,p10297405024843,True.intro⟩ (by decide +kernel)

theorem span3208957 {m : ℕ} (lo : 3208957 ≤ m) (hi : m < 3208969) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208957
  · simpa only [same] using at3208957
  · exact False.elim (no_prime_in_gap (start:=3208958) (ds:=[2,3,2,7,2,433,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3208969 : List Entry := [⟨2,10,4,10297482042899⟩,⟨3,13,6,10297482042667⟩,⟨11,12,5,10297482042803⟩,⟨27,5,9,10297482041827⟩,⟨2,8,7,10297482042773⟩,⟨3,15,10,10297482039329⟩,⟨11,18,2,10297482040387⟩,⟨27,6,11,10297482035059⟩]
private theorem at3208969 : Packed 3208969 :=
  packed_of_table table3208969 (by decide +kernel) ⟨p10297482042899,p10297482042667,p10297482042803,p10297482041827,p10297482042773,p10297482039329,p10297482040387,p10297482035059,True.intro⟩ (by decide +kernel)

theorem span3208969 {m : ℕ} (lo : 3208969 ≤ m) (hi : m < 3208979) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208969
  · simpa only [same] using at3208969
  · exact False.elim (no_prime_in_gap (start:=3208970) (ds:=[2,3,2,37,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208979 : List Entry := [⟨2,10,5,10297546222363⟩,⟨3,5,9,10297546221283⟩,⟨11,9,4,10297546222409⟩,⟨27,15,2,10297546221857⟩,⟨2,7,7,10297546222261⟩,⟨3,3,11,10297546214521⟩,⟨11,20,3,10297546215683⟩,⟨27,11,12,10297546201643⟩]
private theorem at3208979 : Packed 3208979 :=
  packed_of_table table3208979 (by decide +kernel) ⟨p10297546222363,p10297546221283,p10297546222409,p10297546221857,p10297546222261,p10297546214521,p10297546215683,p10297546201643,True.intro⟩ (by decide +kernel)

theorem span3208979 {m : ℕ} (lo : 3208979 ≤ m) (hi : m < 3208999) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208979
  · simpa only [same] using at3208979
  · exact False.elim (no_prime_in_gap (start:=3208980) (ds:=[2,163,2,3,2,5,2,71,2,3,2,53,2,379,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3208999 : List Entry := [⟨2,7,4,10297674581981⟩,⟨3,13,3,10297674581767⟩,⟨11,9,7,10297674581809⟩,⟨27,22,6,10297674564253⟩,⟨2,2,13,10297674527713⟩,⟨3,19,9,10297674576667⟩,⟨11,15,2,10297674581401⟩,⟨27,21,14,10297674428953⟩]
private theorem at3208999 : Packed 3208999 :=
  packed_of_table table3208999 (by decide +kernel) ⟨p10297674581981,p10297674581767,p10297674581809,p10297674564253,p10297674527713,p10297674576667,p10297674581401,p10297674428953,True.intro⟩ (by decide +kernel)

theorem span3208999 {m : ℕ} (lo : 3208999 ≤ m) (hi : m < 3209009) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208999
  · simpa only [same] using at3208999
  · exact False.elim (no_prime_in_gap (start:=3209000) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209009 : List Entry := [⟨2,8,5,10297738762037⟩,⟨3,2,6,10297738762019⟩,⟨11,15,4,10297738761473⟩,⟨27,13,9,10297738760719⟩,⟨2,10,7,10297738761859⟩,⟨3,14,3,10297738761703⟩,⟨11,25,12,10297738666331⟩,⟨27,9,11,10297738754153⟩]
private theorem at3209009 : Packed 3209009 :=
  packed_of_table table3209009 (by decide +kernel) ⟨p10297738762037,p10297738762019,p10297738761473,p10297738760719,p10297738761859,p10297738761703,p10297738666331,p10297738754153,True.intro⟩ (by decide +kernel)

theorem span3209009 {m : ℕ} (lo : 3209009 ≤ m) (hi : m < 3209033) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209009
  · simpa only [same] using at3209009
  · exact False.elim (no_prime_in_gap (start:=3209010) (ds:=[2,13,2,3,2,5,2,7,2,3,2,461,2,751,2,3,2,31,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209033 : List Entry := [⟨2,5,4,10297892795077⟩,⟨3,6,8,10297892794643⟩,⟨11,2,9,10297892793943⟩,⟨27,21,7,10297892784001⟩,⟨2,10,5,10297892795011⟩,⟨3,18,2,10297892792507⟩,⟨11,9,10,10297892792041⟩,⟨27,22,3,10297892777401⟩]
private theorem at3209033 : Packed 3209033 :=
  packed_of_table table3209033 (by decide +kernel) ⟨p10297892795077,p10297892794643,p10297892793943,p10297892784001,p10297892795011,p10297892792507,p10297892792041,p10297892777401,True.intro⟩ (by decide +kernel)

theorem span3209033 {m : ℕ} (lo : 3209033 ≤ m) (hi : m < 3209057) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209033
  · simpa only [same] using at3209033
  · exact False.elim (no_prime_in_gap (start:=3209034) (ds:=[2,5,2,3,2,17,2,11,2,3,2,5,2,37,2,3,2,97,2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209057 : List Entry := [⟨2,11,4,10298046829153⟩,⟨3,6,5,10298046829219⟩,⟨11,7,6,10298046829183⟩,⟨27,9,2,10298046829241⟩,⟨2,4,7,10298046829079⟩,⟨3,13,9,10298046827863⟩,⟨11,18,14,10298046684547⟩,⟨27,22,3,10298046811561⟩]
private theorem at3209057 : Packed 3209057 :=
  packed_of_table table3209057 (by decide +kernel) ⟨p10298046829153,p10298046829219,p10298046829183,p10298046829241,p10298046829079,p10298046827863,p10298046684547,p10298046811561,True.intro⟩ (by decide +kernel)

theorem span3209057 {m : ℕ} (lo : 3209057 ≤ m) (hi : m < 3209077) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209057
  · simpa only [same] using at3209057
  · exact False.elim (no_prime_in_gap (start:=3209058) (ds:=[2,7,2,3,2,11,2,5,2,3,2,59,2,307,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3209077 : List Entry := [⟨2,7,8,10298175191477⟩,⟨3,9,2,10298175191897⟩,⟨11,10,3,10298175191881⟩,⟨27,14,9,10298175190423⟩,⟨2,4,11,10298175184007⟩,⟨3,17,6,10298175190271⟩,⟨11,12,7,10298175191627⟩,⟨27,15,10,10298175188321⟩]
private theorem at3209077 : Packed 3209077 :=
  packed_of_table table3209077 (by decide +kernel) ⟨p10298175191477,p10298175191897,p10298175191881,p10298175190423,p10298175184007,p10298175190271,p10298175191627,p10298175188321,True.intro⟩ (by decide +kernel)

theorem span3209077 {m : ℕ} (lo : 3209077 ≤ m) (hi : m < 3209083) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209077
  · simpa only [same] using at3209077
  · exact False.elim (no_prime_in_gap (start:=3209078) (ds:=[2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3209083 : List Entry := [⟨2,10,13,10298213646547⟩,⟨3,15,7,10298213700113⟩,⟨11,6,8,10298213700451⟩,⟨27,18,10,10298213695307⟩,⟨2,8,14,10298213558741⟩,⟨3,17,6,10298213699231⟩,⟨11,7,9,10298213699731⟩,⟨27,9,11,10298213692961⟩]
private theorem at3209083 : Packed 3209083 :=
  packed_of_table table3209083 (by decide +kernel) ⟨p10298213646547,p10298213700113,p10298213700451,p10298213695307,p10298213558741,p10298213699231,p10298213699731,p10298213692961,True.intro⟩ (by decide +kernel)

theorem span3209083 {m : ℕ} (lo : 3209083 ≤ m) (hi : m < 3209117) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209083
  · simpa only [same] using at3209083
  · exact False.elim (no_prime_in_gap (start:=3209084) (ds:=[2,3,2,7,2,13,2,3,2,139,2,5,2,3,2,67,2,7,2,3,2,5,2,11,2,3,2,29,2,47,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209117 : List Entry := [⟨2,16,5,10298431918679⟩,⟨3,11,6,10298431919539⟩,⟨11,9,7,10298431919497⟩,⟨27,21,4,10298431908761⟩,⟨2,4,11,10298431911767⟩,⟨3,19,3,10298431915507⟩,⟨11,18,10,10298431914091⟩,⟨27,6,13,10298431865419⟩]
private theorem at3209117 : Packed 3209117 :=
  packed_of_table table3209117 (by decide +kernel) ⟨p10298431918679,p10298431919539,p10298431919497,p10298431908761,p10298431911767,p10298431915507,p10298431914091,p10298431865419,True.intro⟩ (by decide +kernel)

theorem span3209117 {m : ℕ} (lo : 3209117 ≤ m) (hi : m < 3209131) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209117
  · simpa only [same] using at3209117
  · exact False.elim (no_prime_in_gap (start:=3209118) (ds:=[2,19,2,3,2,353,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
