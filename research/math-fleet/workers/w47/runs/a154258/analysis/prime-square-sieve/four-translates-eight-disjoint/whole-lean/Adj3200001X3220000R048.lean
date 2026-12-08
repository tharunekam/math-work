import AdjacentEightKernel
import Adj3200001X3220000P244
import Adj3200001X3220000P245

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3206993 : List Entry := [⟨2,5,4,10284804102037⟩,⟨3,11,3,10284804101959⟩,⟨11,7,6,10284804101983⟩,⟨27,2,9,10284804100919⟩,⟨2,8,7,10284804101861⟩,⟨3,15,5,10284804101417⟩,⟨11,9,10,10284804099001⟩,⟨27,27,11,10284803897737⟩]
private theorem at3206993 : Packed 3206993 :=
  packed_of_table table3206993 (by decide +kernel) ⟨p10284804102037,p10284804101959,p10284804101983,p10284804100919,p10284804101861,p10284804101417,p10284804099001,p10284803897737,True.intro⟩ (by decide +kernel)

theorem span3206993 {m : ℕ} (lo : 3206993 ≤ m) (hi : m < 3207007) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206993
  · simpa only [same] using at3206993
  · exact False.elim (no_prime_in_gap (start:=3206994) (ds:=[2,5,2,3,2,17,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3207007 : List Entry := [⟨2,13,4,10284893897809⟩,⟨3,2,3,10284893898047⟩,⟨11,16,9,10284893895917⟩,⟨27,11,6,10284893897923⟩,⟨2,4,13,10284893843759⟩,⟨3,9,2,10284893898017⟩,⟨11,14,12,10284893876947⟩,⟨27,6,7,10284893897899⟩]
private theorem at3207007 : Packed 3207007 :=
  packed_of_table table3207007 (by decide +kernel) ⟨p10284893897809,p10284893898047,p10284893895917,p10284893897923,p10284893843759,p10284893898017,p10284893876947,p10284893897899,True.intro⟩ (by decide +kernel)

theorem span3207007 {m : ℕ} (lo : 3207007 ≤ m) (hi : m < 3207013) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207007
  · simpa only [same] using at3207007
  · exact False.elim (no_prime_in_gap (start:=3207008) (ds:=[2,3,2,131,2]) (by decide +kernel) (by omega) hi prime)

private def table3207013 : List Entry := [⟨2,4,2,10284932382167⟩,⟨3,17,3,10284932380571⟩,⟨11,10,6,10284932382061⟩,⟨27,9,7,10284932381993⟩,⟨2,13,4,10284932381929⟩,⟨3,6,11,10284932374243⟩,⟨11,18,5,10284932379571⟩,⟨27,12,8,10284932381611⟩]
private theorem at3207013 : Packed 3207013 :=
  packed_of_table table3207013 (by decide +kernel) ⟨p10284932382167,p10284932380571,p10284932382061,p10284932381993,p10284932381929,p10284932374243,p10284932379571,p10284932381611,True.intro⟩ (by decide +kernel)

theorem span3207013 {m : ℕ} (lo : 3207013 ≤ m) (hi : m < 3207019) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207013
  · simpa only [same] using at3207013
  · exact False.elim (no_prime_in_gap (start:=3207014) (ds:=[2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3207019 : List Entry := [⟨2,2,4,10284970866353⟩,⟨3,9,7,10284970866161⟩,⟨11,10,6,10284970866253⟩,⟨27,13,9,10284970864999⟩,⟨2,8,10,10284970863317⟩,⟨3,3,8,10284970865921⟩,⟨11,15,5,10284970865737⟩,⟨27,18,2,10284970863803⟩]
private theorem at3207019 : Packed 3207019 :=
  packed_of_table table3207019 (by decide +kernel) ⟨p10284970866353,p10284970866161,p10284970866253,p10284970864999,p10284970863317,p10284970865921,p10284970865737,p10284970863803,True.intro⟩ (by decide +kernel)

theorem span3207019 {m : ℕ} (lo : 3207019 ≤ m) (hi : m < 3207031) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207019
  · simpa only [same] using at3207019
  · exact False.elim (no_prime_in_gap (start:=3207020) (ds:=[2,3,2,29,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3207031 : List Entry := [⟨2,4,2,10285047834959⟩,⟨3,3,5,10285047834937⟩,⟨11,18,4,10285047832379⟩,⟨27,7,6,10285047834911⟩,⟨2,8,7,10285047834773⟩,⟨3,11,3,10285047834871⟩,⟨11,20,9,10285047827051⟩,⟨27,15,13,10285047780089⟩]
private theorem at3207031 : Packed 3207031 :=
  packed_of_table table3207031 (by decide +kernel) ⟨p10285047834959,p10285047834937,p10285047832379,p10285047834911,p10285047834773,p10285047834871,p10285047827051,p10285047780089,True.intro⟩ (by decide +kernel)

theorem span3207031 {m : ℕ} (lo : 3207031 ≤ m) (hi : m < 3207041) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207031
  · simpa only [same] using at3207031
  · exact False.elim (no_prime_in_gap (start:=3207032) (ds:=[2,3,2,5,2,83,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207041 : List Entry := [⟨2,8,5,10285111975637⟩,⟨3,19,3,10285111971499⟩,⟨11,10,6,10285111975573⟩,⟨27,15,2,10285111975097⟩,⟨2,2,7,10285111975513⟩,⟨3,21,11,10285111956817⟩,⟨11,11,12,10285111954867⟩,⟨27,18,10,10285111970099⟩]
private theorem at3207041 : Packed 3207041 :=
  packed_of_table table3207041 (by decide +kernel) ⟨p10285111975637,p10285111971499,p10285111975573,p10285111975097,p10285111975513,p10285111956817,p10285111954867,p10285111970099,True.intro⟩ (by decide +kernel)

theorem span3207041 {m : ℕ} (lo : 3207041 ≤ m) (hi : m < 3207047) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207041
  · simpa only [same] using at3207041
  · exact False.elim (no_prime_in_gap (start:=3207042) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207047 : List Entry := [⟨2,5,4,10285150460197⟩,⟨3,10,6,10285150460093⟩,⟨11,12,7,10285150459907⟩,⟨27,11,9,10285150458991⟩,⟨2,17,10,10285150455589⟩,⟨3,6,8,10285150459763⟩,⟨11,24,5,10285150413827⟩,⟨27,4,12,10285150439497⟩]
private theorem at3207047 : Packed 3207047 :=
  packed_of_table table3207047 (by decide +kernel) ⟨p10285150460197,p10285150460093,p10285150459907,p10285150458991,p10285150455589,p10285150459763,p10285150413827,p10285150439497,True.intro⟩ (by decide +kernel)

theorem span3207047 {m : ℕ} (lo : 3207047 ≤ m) (hi : m < 3207077) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207047
  · simpa only [same] using at3207047
  · exact False.elim (no_prime_in_gap (start:=3207048) (ds:=[2,37,2,3,2,101,2,5,2,3,2,331,2,11,2,3,2,5,2,17,2,3,2,7,2,499,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207077 : List Entry := [⟨2,13,4,10285342883689⟩,⟨3,9,5,10285342883873⟩,⟨11,16,9,10285342881797⟩,⟨27,2,6,10285342883891⟩,⟨2,7,10,10285342880893⟩,⟨3,18,7,10285342881179⟩,⟨11,14,12,10285342862827⟩,⟨27,19,3,10285342879771⟩]
private theorem at3207077 : Packed 3207077 :=
  packed_of_table table3207077 (by decide +kernel) ⟨p10285342883689,p10285342883873,p10285342881797,p10285342883891,p10285342880893,p10285342881179,p10285342862827,p10285342879771,True.intro⟩ (by decide +kernel)

theorem span3207077 {m : ℕ} (lo : 3207077 ≤ m) (hi : m < 3207079) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207077
  · simpa only [same] using at3207077
  · exact False.elim (no_prime_in_gap (start:=3207078) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3207079 : List Entry := [⟨2,8,5,10285355712197⟩,⟨3,12,4,10285355712091⟩,⟨11,6,8,10285355711803⟩,⟨27,5,9,10285355711107⟩,⟨2,16,7,10285355711087⟩,⟨3,14,3,10285355711863⟩,⟨11,18,10,10285355706643⟩,⟨27,17,6,10285355710607⟩]
private theorem at3207079 : Packed 3207079 :=
  packed_of_table table3207079 (by decide +kernel) ⟨p10285355712197,p10285355712091,p10285355711803,p10285355711107,p10285355711087,p10285355711863,p10285355706643,p10285355710607,True.intro⟩ (by decide +kernel)

theorem span3207079 {m : ℕ} (lo : 3207079 ≤ m) (hi : m < 3207091) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207079
  · simpa only [same] using at3207079
  · exact False.elim (no_prime_in_gap (start:=3207080) (ds:=[2,3,2,11,2,5,2,3,2,67,2]) (by decide +kernel) (by omega) hi prime)

private def table3207091 : List Entry := [⟨2,17,5,10285432680661⟩,⟨3,13,6,10285432681987⟩,⟨11,16,3,10285432681301⟩,⟨27,6,8,10285432681859⟩,⟨2,19,4,10285432678093⟩,⟨3,21,11,10285432663417⟩,⟨11,25,12,10285432586531⟩,⟨27,15,7,10285432681529⟩]
private theorem at3207091 : Packed 3207091 :=
  packed_of_table table3207091 (by decide +kernel) ⟨p10285432680661,p10285432681987,p10285432681301,p10285432681859,p10285432678093,p10285432663417,p10285432586531,p10285432681529,True.intro⟩ (by decide +kernel)

theorem span3207091 {m : ℕ} (lo : 3207091 ≤ m) (hi : m < 3207119) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207091
  · simpa only [same] using at3207091
  · exact False.elim (no_prime_in_gap (start:=3207092) (ds:=[2,3,2,5,2,23,2,3,2,17,2,257,2,3,2,109,2,73,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
