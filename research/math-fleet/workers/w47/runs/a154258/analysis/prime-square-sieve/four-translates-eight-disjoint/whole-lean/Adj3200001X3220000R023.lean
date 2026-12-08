import AdjacentEightKernel
import Adj3200001X3220000P223
import Adj3200001X3220000P224

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3203111 : List Entry := [⟨2,13,4,10259920078081⟩,⟨3,14,3,10259920077943⟩,⟨11,9,7,10259920078129⟩,⟨27,7,6,10259920078271⟩,⟨2,11,8,10259920077793⟩,⟨3,21,2,10259920067377⟩,⟨11,18,11,10259920067827⟩,⟨27,15,17,10259917527329⟩]
private theorem at3203111 : Packed 3203111 :=
  packed_of_table table3203111 (by decide +kernel) ⟨p10259920078081,p10259920077943,p10259920078129,p10259920078271,p10259920077793,p10259920067377,p10259920067827,p10259917527329,True.intro⟩ (by decide +kernel)

theorem span3203111 {m : ℕ} (lo : 3203111 ≤ m) (hi : m < 3203117) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203111
  · simpa only [same] using at3203111
  · exact False.elim (no_prime_in_gap (start:=3203112) (ds:=[2,43,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203117 : List Entry := [⟨2,4,7,10259958515519⟩,⟨3,9,5,10259958515633⟩,⟨11,7,3,10259958515683⟩,⟨27,18,2,10259958513131⟩,⟨2,19,4,10259958511501⟩,⟨3,2,6,10259958515627⟩,⟨11,10,9,10259958514489⟩,⟨27,3,10,10259958512689⟩]
private theorem at3203117 : Packed 3203117 :=
  packed_of_table table3203117 (by decide +kernel) ⟨p10259958515519,p10259958515633,p10259958515683,p10259958513131,p10259958511501,p10259958515627,p10259958514489,p10259958512689,True.intro⟩ (by decide +kernel)

theorem span3203117 {m : ℕ} (lo : 3203117 ≤ m) (hi : m < 3203129) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203117
  · simpa only [same] using at3203117
  · exact False.elim (no_prime_in_gap (start:=3203118) (ds:=[2,281,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203129 : List Entry := [⟨2,5,4,10260035390629⟩,⟨3,6,7,10260035390467⟩,⟨11,2,6,10260035390587⟩,⟨27,13,3,10260035390431⟩,⟨2,8,2,10260035390621⟩,⟨3,10,9,10260035389433⟩,⟨11,12,11,10260035382587⟩,⟨27,22,12,10260035352221⟩]
private theorem at3203129 : Packed 3203129 :=
  packed_of_table table3203129 (by decide +kernel) ⟨p10260035390629,p10260035390467,p10260035390587,p10260035390431,p10260035390621,p10260035389433,p10260035382587,p10260035352221,True.intro⟩ (by decide +kernel)

theorem span3203129 {m : ℕ} (lo : 3203129 ≤ m) (hi : m < 3203147) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203129
  · simpa only [same] using at3203129
  · exact False.elim (no_prime_in_gap (start:=3203130) (ds:=[2,241,2,3,2,5,2,7,2,3,2,23,2,797,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203147 : List Entry := [⟨2,7,4,10260150703589⟩,⟨3,6,8,10260150703163⟩,⟨11,16,6,10260150702569⟩,⟨27,9,11,10260150695681⟩,⟨2,17,5,10260150701989⟩,⟨3,15,10,10260150699977⟩,⟨11,2,9,10260150702463⟩,⟨27,4,12,10260150682897⟩]
private theorem at3203147 : Packed 3203147 :=
  packed_of_table table3203147 (by decide +kernel) ⟨p10260150703589,p10260150703163,p10260150702569,p10260150695681,p10260150701989,p10260150699977,p10260150702463,p10260150682897,True.intro⟩ (by decide +kernel)

theorem span3203147 {m : ℕ} (lo : 3203147 ≤ m) (hi : m < 3203149) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203147
  · simpa only [same] using at3203147
  · exact False.elim (no_prime_in_gap (start:=3203148) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3203149 : List Entry := [⟨2,8,5,10260163516157⟩,⟨3,2,6,10260163516139⟩,⟨11,10,3,10260163516153⟩,⟨27,5,9,10260163515067⟩,⟨2,14,4,10260163515817⟩,⟨3,6,7,10260163516027⟩,⟨11,18,11,10260163505707⟩,⟨27,9,10,10260163513169⟩]
private theorem at3203149 : Packed 3203149 :=
  packed_of_table table3203149 (by decide +kernel) ⟨p10260163516157,p10260163516139,p10260163516153,p10260163515067,p10260163515817,p10260163516027,p10260163505707,p10260163513169,True.intro⟩ (by decide +kernel)

theorem span3203149 {m : ℕ} (lo : 3203149 ≤ m) (hi : m < 3203177) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203149
  · simpa only [same] using at3203149
  · exact False.elim (no_prime_in_gap (start:=3203150) (ds:=[2,3,2,19,2,5,2,3,2,1061,2,13,2,3,2,5,2,11,2,3,2,61,2,1423,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203177 : List Entry := [⟨2,8,2,10260342893309⟩,⟨3,2,6,10260342893267⟩,⟨11,12,7,10260342893027⟩,⟨27,6,10,10260342890323⟩,⟨2,11,4,10260342893233⟩,⟨3,15,5,10260342892697⟩,⟨11,3,8,10260342892897⟩,⟨27,4,12,10260342872617⟩]
private theorem at3203177 : Packed 3203177 :=
  packed_of_table table3203177 (by decide +kernel) ⟨p10260342893309,p10260342893267,p10260342893027,p10260342890323,p10260342893233,p10260342892697,p10260342892897,p10260342872617,True.intro⟩ (by decide +kernel)

theorem span3203177 {m : ℕ} (lo : 3203177 ≤ m) (hi : m < 3203243) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203177
  · simpa only [same] using at3203177
  · exact False.elim (no_prime_in_gap (start:=3203178) (ds:=[2,7,2,3,2,109,2,5,2,3,2,11,2,17,2,3,2,5,2,103,2,3,2,37,2,67,2,3,2,7,2,1373,2,3,2,13,2,5,2,3,2,83,2,7,2,3,2,5,2,167,2,3,2,97,2,11,2,3,2,1039,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203243 : List Entry := [⟨2,4,2,10260765717047⟩,⟨3,6,5,10260765717019⟩,⟨11,16,6,10260765716009⟩,⟨27,14,12,10260765695963⟩,⟨2,7,7,10260765716869⟩,⟨3,11,3,10260765716959⟩,⟨11,18,4,10260765714467⟩,⟨27,27,8,10260765520217⟩]
private theorem at3203243 : Packed 3203243 :=
  packed_of_table table3203243 (by decide +kernel) ⟨p10260765717047,p10260765717019,p10260765716009,p10260765695963,p10260765716869,p10260765716959,p10260765714467,p10260765520217,True.intro⟩ (by decide +kernel)

theorem span3203243 {m : ℕ} (lo : 3203243 ≤ m) (hi : m < 3203251) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203243
  · simpa only [same] using at3203243
  · exact False.elim (no_prime_in_gap (start:=3203244) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3203251 : List Entry := [⟨2,2,4,10260816968993⟩,⟨3,3,5,10260816968977⟩,⟨11,16,3,10260816968021⟩,⟨27,9,10,10260816965969⟩,⟨2,8,2,10260816968981⟩,⟨3,6,7,10260816968827⟩,⟨11,10,9,10260816967801⟩,⟨27,19,12,10260816944111⟩]
private theorem at3203251 : Packed 3203251 :=
  packed_of_table table3203251 (by decide +kernel) ⟨p10260816968993,p10260816968977,p10260816968021,p10260816965969,p10260816968981,p10260816968827,p10260816967801,p10260816944111,True.intro⟩ (by decide +kernel)

theorem span3203251 {m : ℕ} (lo : 3203251 ≤ m) (hi : m < 3203257) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203251
  · simpa only [same] using at3203251
  · exact False.elim (no_prime_in_gap (start:=3203252) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3203257 : List Entry := [⟨2,14,8,10260855407233⟩,⟨3,5,3,10260855408043⟩,⟨11,4,6,10260855407993⟩,⟨27,11,9,10260855406831⟩,⟨2,23,2,10260855379393⟩,⟨3,15,7,10260855407273⟩,⟨11,17,12,10260855385727⟩,⟨27,18,10,10260855402467⟩]
private theorem at3203257 : Packed 3203257 :=
  packed_of_table table3203257 (by decide +kernel) ⟨p10260855407233,p10260855408043,p10260855407993,p10260855406831,p10260855379393,p10260855407273,p10260855385727,p10260855402467,True.intro⟩ (by decide +kernel)

theorem span3203257 {m : ℕ} (lo : 3203257 ≤ m) (hi : m < 3203273) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203257
  · simpa only [same] using at3203257
  · exact False.elim (no_prime_in_gap (start:=3203258) (ds:=[2,3,2,31,2,7,2,3,2,19,2,1571,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203273 : List Entry := [⟨2,7,7,10260957912349⟩,⟨3,5,3,10260957912523⟩,⟨11,21,8,10260957901153⟩,⟨27,11,9,10260957911311⟩,⟨2,17,10,10260957907909⟩,⟨3,9,11,10260957904577⟩,⟨11,24,5,10260957866147⟩,⟨27,27,2,10260957716137⟩]
private theorem at3203273 : Packed 3203273 :=
  packed_of_table table3203273 (by decide +kernel) ⟨p10260957912349,p10260957912523,p10260957901153,p10260957911311,p10260957907909,p10260957904577,p10260957866147,p10260957716137,True.intro⟩ (by decide +kernel)

theorem span3203273 {m : ℕ} (lo : 3203273 ≤ m) (hi : m < 3203281) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203273
  · simpa only [same] using at3203273
  · exact False.elim (no_prime_in_gap (start:=3203274) (ds:=[2,5,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
