import AdjacentEightKernel
import Adj3200001X3220000P313
import Adj3200001X3220000P314

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3219179 : List Entry := [⟨2,5,4,10363113434029⟩,⟨3,11,3,10363113433951⟩,⟨11,9,8,10363113433577⟩,⟨27,10,6,10363113433949⟩,⟨2,8,2,10363113434021⟩,⟨3,6,7,10363113433867⟩,⟨11,20,15,10363113055187⟩,⟨27,18,11,10363113423563⟩]
private theorem at3219179 : Packed 3219179 :=
  packed_of_table table3219179 (by decide +kernel) ⟨p10363113434029,p10363113433951,p10363113433577,p10363113433949,p10363113434021,p10363113433867,p10363113055187,p10363113423563,True.intro⟩ (by decide +kernel)

theorem span3219179 {m : ℕ} (lo : 3219179 ≤ m) (hi : m < 3219193) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219179
  · simpa only [same] using at3219179
  · exact False.elim (no_prime_in_gap (start:=3219180) (ds:=[2,7,2,3,2,5,2,439,2,3,2,293,2]) (by decide +kernel) (by omega) hi prime)

private def table3219193 : List Entry := [⟨2,4,5,10363203571223⟩,⟨3,3,8,10363203570809⟩,⟨11,18,10,10363203565651⟩,⟨27,2,6,10363203571211⟩,⟨2,19,4,10363203567061⟩,⟨3,17,3,10363203569651⟩,⟨11,22,12,10363203532813⟩,⟨27,14,9,10363203569743⟩]
private theorem at3219193 : Packed 3219193 :=
  packed_of_table table3219193 (by decide +kernel) ⟨p10363203571223,p10363203570809,p10363203565651,p10363203571211,p10363203567061,p10363203569651,p10363203532813,p10363203569743,True.intro⟩ (by decide +kernel)

theorem span3219193 {m : ℕ} (lo : 3219193 ≤ m) (hi : m < 3219199) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219193
  · simpa only [same] using at3219193
  · exact False.elim (no_prime_in_gap (start:=3219194) (ds:=[2,3,2,41,2]) (by decide +kernel) (by omega) hi prime)

private def table3219199 : List Entry := [⟨2,7,4,10363242201581⟩,⟨3,14,3,10363242201223⟩,⟨11,18,2,10363242199027⟩,⟨27,21,7,10363242190513⟩,⟨2,8,10,10363242198557⟩,⟨3,12,8,10363242201019⟩,⟨11,28,6,10363241883737⟩,⟨27,5,12,10363242180887⟩]
private theorem at3219199 : Packed 3219199 :=
  packed_of_table table3219199 (by decide +kernel) ⟨p10363242201581,p10363242201223,p10363242199027,p10363242190513,p10363242198557,p10363242201019,p10363241883737,p10363242180887,True.intro⟩ (by decide +kernel)

theorem span3219199 {m : ℕ} (lo : 3219199 ≤ m) (hi : m < 3219221) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219199
  · simpa only [same] using at3219199
  · exact False.elim (no_prime_in_gap (start:=3219200) (ds:=[2,3,2,13,2,5,2,3,2,7,2,71,2,3,2,5,2,59,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219221 : List Entry := [⟨2,7,4,10363383846821⟩,⟨3,12,8,10363383846259⟩,⟨11,9,5,10363383846793⟩,⟨27,5,9,10363383845707⟩,⟨2,16,7,10363383845687⟩,⟨3,3,10,10363383843817⟩,⟨11,15,2,10363383846241⟩,⟨27,18,11,10363383836363⟩]
private theorem at3219221 : Packed 3219221 :=
  packed_of_table table3219221 (by decide +kernel) ⟨p10363383846821,p10363383846259,p10363383846793,p10363383845707,p10363383845687,p10363383843817,p10363383846241,p10363383836363,True.intro⟩ (by decide +kernel)

theorem span3219221 {m : ℕ} (lo : 3219221 ≤ m) (hi : m < 3219233) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219221
  · simpa only [same] using at3219221
  · exact False.elim (no_prime_in_gap (start:=3219222) (ds:=[2,7,2,3,2,11,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219233 : List Entry := [⟨2,4,5,10363461108263⟩,⟨3,15,7,10363461107513⟩,⟨11,17,3,10363461106699⟩,⟨27,13,6,10363461108019⟩,⟨2,14,8,10363461107473⟩,⟨3,6,10,10363461105259⟩,⟨11,10,12,10363461087509⟩,⟨27,11,9,10363461107071⟩]
private theorem at3219233 : Packed 3219233 :=
  packed_of_table table3219233 (by decide +kernel) ⟨p10363461108263,p10363461107513,p10363461106699,p10363461108019,p10363461107473,p10363461105259,p10363461087509,p10363461107071,True.intro⟩ (by decide +kernel)

theorem span3219233 {m : ℕ} (lo : 3219233 ≤ m) (hi : m < 3219247) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219233
  · simpa only [same] using at3219233
  · exact False.elim (no_prime_in_gap (start:=3219234) (ds:=[2,5,2,3,2,17,2,23,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3219247 : List Entry := [⟨2,2,4,10363551247001⟩,⟨3,9,5,10363551246953⟩,⟨11,3,8,10363551246577⟩,⟨27,14,9,10363551245503⟩,⟨2,10,7,10363551246787⟩,⟨3,19,6,10363551242767⟩,⟨11,16,3,10363551246029⟩,⟨27,15,10,10363551243401⟩]
private theorem at3219247 : Packed 3219247 :=
  packed_of_table table3219247 (by decide +kernel) ⟨p10363551247001,p10363551246953,p10363551246577,p10363551245503,p10363551246787,p10363551242767,p10363551246029,p10363551243401,True.intro⟩ (by decide +kernel)

theorem span3219247 {m : ℕ} (lo : 3219247 ≤ m) (hi : m < 3219253) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219247
  · simpa only [same] using at3219247
  · exact False.elim (no_prime_in_gap (start:=3219248) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3219253 : List Entry := [⟨2,16,2,10363589877023⟩,⟨3,11,6,10363589877859⟩,⟨11,15,4,10363589877401⟩,⟨27,14,9,10363589876503⟩,⟨2,4,10,10363589874983⟩,⟨3,21,7,10363589866897⟩,⟨11,9,14,10363589735857⟩,⟨27,19,3,10363589873851⟩]
private theorem at3219253 : Packed 3219253 :=
  packed_of_table table3219253 (by decide +kernel) ⟨p10363589877023,p10363589877859,p10363589877401,p10363589876503,p10363589874983,p10363589866897,p10363589735857,p10363589873851,True.intro⟩ (by decide +kernel)

theorem span3219253 {m : ℕ} (lo : 3219253 ≤ m) (hi : m < 3219269) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219253
  · simpa only [same] using at3219253
  · exact False.elim (no_prime_in_gap (start:=3219254) (ds:=[2,3,2,31,2,37,2,3,2,1259,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219269 : List Entry := [⟨2,17,5,10363692892741⟩,⟨3,11,3,10363692894271⟩,⟨11,9,7,10363692894169⟩,⟨27,18,11,10363692883883⟩,⟨2,22,8,10363692876211⟩,⟨3,15,10,10363692890729⟩,⟨11,10,9,10363692893161⟩,⟨27,21,4,10363692883433⟩]
private theorem at3219269 : Packed 3219269 :=
  packed_of_table table3219269 (by decide +kernel) ⟨p10363692892741,p10363692894271,p10363692894169,p10363692883883,p10363692876211,p10363692890729,p10363692893161,p10363692883433,True.intro⟩ (by decide +kernel)

theorem span3219269 {m : ℕ} (lo : 3219269 ≤ m) (hi : m < 3219289) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219269
  · simpa only [same] using at3219269
  · exact False.elim (no_prime_in_gap (start:=3219270) (ds:=[2,11,2,3,2,5,2,1321,2,3,2,13,2,67,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)

private def table3219289 : List Entry := [⟨2,2,5,10363821665497⟩,⟨3,6,4,10363821665507⟩,⟨11,15,8,10363821664481⟩,⟨27,14,3,10363821665167⟩,⟨2,26,7,10363821543961⟩,⟨3,3,13,10363821611233⟩,⟨11,23,6,10363821636811⟩,⟨27,9,11,10363821657593⟩]
private theorem at3219289 : Packed 3219289 :=
  packed_of_table table3219289 (by decide +kernel) ⟨p10363821665497,p10363821665507,p10363821664481,p10363821665167,p10363821543961,p10363821611233,p10363821636811,p10363821657593,True.intro⟩ (by decide +kernel)

theorem span3219289 {m : ℕ} (lo : 3219289 ≤ m) (hi : m < 3219299) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219289
  · simpa only [same] using at3219289
  · exact False.elim (no_prime_in_gap (start:=3219290) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3219299 : List Entry := [⟨2,7,4,10363886051381⟩,⟨3,9,2,10363886051369⟩,⟨11,10,6,10363886051293⟩,⟨27,5,9,10363886050267⟩,⟨2,2,8,10363886050961⟩,⟨3,6,10,10363886048371⟩,⟨11,11,12,10363886030587⟩,⟨27,18,11,10363886040923⟩]
private theorem at3219299 : Packed 3219299 :=
  packed_of_table table3219299 (by decide +kernel) ⟨p10363886051381,p10363886051369,p10363886051293,p10363886050267,p10363886050961,p10363886048371,p10363886030587,p10363886040923,True.intro⟩ (by decide +kernel)

theorem span3219299 {m : ℕ} (lo : 3219299 ≤ m) (hi : m < 3219301) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219299
  · simpa only [same] using at3219299
  · exact False.elim (no_prime_in_gap (start:=3219300) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
