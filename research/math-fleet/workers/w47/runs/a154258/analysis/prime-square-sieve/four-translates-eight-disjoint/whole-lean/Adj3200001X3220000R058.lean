import AdjacentEightKernel
import Adj3200001X3220000P252
import Adj3200001X3220000P253

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3208459 : List Entry := [⟨2,8,2,10294209154661⟩,⟨3,17,3,10294209153083⟩,⟨11,10,6,10294209154573⟩,⟨27,2,9,10294209153551⟩,⟨2,14,4,10294209154297⟩,⟨3,18,7,10294209151931⟩,⟨11,9,11,10294209146737⟩,⟨27,4,12,10294209133969⟩]
private theorem at3208459 : Packed 3208459 :=
  packed_of_table table3208459 (by decide +kernel) ⟨p10294209154661,p10294209153083,p10294209154573,p10294209153551,p10294209154297,p10294209151931,p10294209146737,p10294209133969,True.intro⟩ (by decide +kernel)

theorem span3208459 {m : ℕ} (lo : 3208459 ≤ m) (hi : m < 3208463) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208459
  · simpa only [same] using at3208459
  · exact False.elim (no_prime_in_gap (start:=3208460) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208463 : List Entry := [⟨2,13,4,10294234822129⟩,⟨3,9,7,10294234822169⟩,⟨11,10,3,10294234822321⟩,⟨27,11,9,10294234821151⟩,⟨2,16,5,10294234821359⟩,⟨3,18,11,10294234811867⟩,⟨11,15,8,10294234821329⟩,⟨27,21,2,10294234811449⟩]
private theorem at3208463 : Packed 3208463 :=
  packed_of_table table3208463 (by decide +kernel) ⟨p10294234822129,p10294234822169,p10294234822321,p10294234821151,p10294234821359,p10294234811867,p10294234821329,p10294234811449,True.intro⟩ (by decide +kernel)

theorem span3208463 {m : ℕ} (lo : 3208463 ≤ m) (hi : m < 3208481) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208463
  · simpa only [same] using at3208463
  · exact False.elim (no_prime_in_gap (start:=3208464) (ds:=[2,5,2,3,2,11,2,7,2,3,2,5,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208481 : List Entry := [⟨2,10,2,10294350327307⟩,⟨3,11,3,10294350327271⟩,⟨11,12,7,10294350327059⟩,⟨27,2,6,10294350327323⟩,⟨2,17,5,10294350325741⟩,⟨3,15,10,10294350323729⟩,⟨11,18,4,10294350324779⟩,⟨27,6,11,10294350319459⟩]
private theorem at3208481 : Packed 3208481 :=
  packed_of_table table3208481 (by decide +kernel) ⟨p10294350327307,p10294350327271,p10294350327059,p10294350327323,p10294350325741,p10294350323729,p10294350324779,p10294350319459,True.intro⟩ (by decide +kernel)

theorem span3208481 {m : ℕ} (lo : 3208481 ≤ m) (hi : m < 3208483) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208481
  · simpa only [same] using at3208481
  · exact False.elim (no_prime_in_gap (start:=3208482) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3208483 : List Entry := [⟨2,2,8,10294363160849⟩,⟨3,5,6,10294363161223⟩,⟨11,16,3,10294363160309⟩,⟨27,15,7,10294363160537⟩,⟨2,17,2,10294363159693⟩,⟨3,12,4,10294363161139⟩,⟨11,4,9,10294363160141⟩,⟨27,18,5,10294363158707⟩]
private theorem at3208483 : Packed 3208483 :=
  packed_of_table table3208483 (by decide +kernel) ⟨p10294363160849,p10294363161223,p10294363160309,p10294363160537,p10294363159693,p10294363161139,p10294363160141,p10294363158707,True.intro⟩ (by decide +kernel)

theorem span3208483 {m : ℕ} (lo : 3208483 ≤ m) (hi : m < 3208489) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208483
  · simpa only [same] using at3208483
  · exact False.elim (no_prime_in_gap (start:=3208484) (ds:=[2,3,2,1433,2]) (by decide +kernel) (by omega) hi prime)

private def table3208489 : List Entry := [⟨2,10,5,10294401663043⟩,⟨3,6,4,10294401663107⟩,⟨11,15,2,10294401662521⟩,⟨27,9,10,10294401660089⟩,⟨2,8,7,10294401662933⟩,⟨3,3,8,10294401662681⟩,⟨11,16,6,10294401662081⟩,⟨27,19,3,10294401658963⟩]
private theorem at3208489 : Packed 3208489 :=
  packed_of_table table3208489 (by decide +kernel) ⟨p10294401663043,p10294401663107,p10294401662521,p10294401660089,p10294401662933,p10294401662681,p10294401662081,p10294401658963,True.intro⟩ (by decide +kernel)

theorem span3208489 {m : ℕ} (lo : 3208489 ≤ m) (hi : m < 3208493) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208489
  · simpa only [same] using at3208489
  · exact False.elim (no_prime_in_gap (start:=3208490) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208493 : List Entry := [⟨2,4,2,10294427331047⟩,⟨3,15,10,10294427327417⟩,⟨11,2,9,10294427329903⟩,⟨27,11,6,10294427330923⟩,⟨2,17,5,10294427329429⟩,⟨3,5,12,10294427310311⟩,⟨11,7,15,10294426958947⟩,⟨27,3,11,10294427323153⟩]
private theorem at3208493 : Packed 3208493 :=
  packed_of_table table3208493 (by decide +kernel) ⟨p10294427331047,p10294427327417,p10294427329903,p10294427330923,p10294427329429,p10294427310311,p10294426958947,p10294427323153,True.intro⟩ (by decide +kernel)

theorem span3208493 {m : ℕ} (lo : 3208493 ≤ m) (hi : m < 3208501) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208493
  · simpa only [same] using at3208493
  · exact False.elim (no_prime_in_gap (start:=3208494) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3208501 : List Entry := [⟨2,2,4,10294478666993⟩,⟨3,11,3,10294478666911⟩,⟨11,3,8,10294478666569⟩,⟨27,7,9,10294478665859⟩,⟨2,8,10,10294478663957⟩,⟨3,13,6,10294478666707⟩,⟨11,15,2,10294478666401⟩,⟨27,6,11,10294478659099⟩]
private theorem at3208501 : Packed 3208501 :=
  packed_of_table table3208501 (by decide +kernel) ⟨p10294478666993,p10294478666911,p10294478666569,p10294478665859,p10294478663957,p10294478666707,p10294478666401,p10294478659099,True.intro⟩ (by decide +kernel)

theorem span3208501 {m : ℕ} (lo : 3208501 ≤ m) (hi : m < 3208507) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208501
  · simpa only [same] using at3208501
  · exact False.elim (no_prime_in_gap (start:=3208502) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3208507 : List Entry := [⟨2,4,2,10294517169047⟩,⟨3,6,8,10294517168603⟩,⟨11,10,6,10294517168941⟩,⟨27,15,7,10294517168297⟩,⟨2,13,4,10294517168809⟩,⟨3,17,9,10294517166299⟩,⟨11,16,3,10294517168069⟩,⟨27,18,5,10294517166467⟩]
private theorem at3208507 : Packed 3208507 :=
  packed_of_table table3208507 (by decide +kernel) ⟨p10294517169047,p10294517168603,p10294517168941,p10294517168297,p10294517168809,p10294517166299,p10294517168069,p10294517166467,True.intro⟩ (by decide +kernel)

theorem span3208507 {m : ℕ} (lo : 3208507 ≤ m) (hi : m < 3208547) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208507
  · simpa only [same] using at3208507
  · exact False.elim (no_prime_in_gap (start:=3208508) (ds:=[2,3,2,19,2,7,2,3,2,13,2,229,2,3,2,23,2,5,2,3,2,17,2,29,2,3,2,5,2,41,2,3,2,7,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208547 : List Entry := [⟨2,10,4,10294773851147⟩,⟨3,3,8,10294773850769⟩,⟨11,7,3,10294773851203⟩,⟨27,11,6,10294773851083⟩,⟨2,23,10,10294773819529⟩,⟨3,15,2,10294773850601⟩,⟨11,9,5,10294773851161⟩,⟨27,17,9,10294773848483⟩]
private theorem at3208547 : Packed 3208547 :=
  packed_of_table table3208547 (by decide +kernel) ⟨p10294773851147,p10294773850769,p10294773851203,p10294773851083,p10294773819529,p10294773850601,p10294773851161,p10294773848483,True.intro⟩ (by decide +kernel)

theorem span3208547 {m : ℕ} (lo : 3208547 ≤ m) (hi : m < 3208559) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208547
  · simpa only [same] using at3208547
  · exact False.elim (no_prime_in_gap (start:=3208548) (ds:=[2,19,2,3,2,103,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208559 : List Entry := [⟨2,16,7,10294850855327⟩,⟨3,13,6,10294850856187⟩,⟨11,3,8,10294850856049⟩,⟨27,15,5,10294850855873⟩,⟨2,26,13,10294850680801⟩,⟨3,6,10,10294850853451⟩,⟨11,18,2,10294850853907⟩,⟨27,10,9,10294850855297⟩]
private theorem at3208559 : Packed 3208559 :=
  packed_of_table table3208559 (by decide +kernel) ⟨p10294850855327,p10294850856187,p10294850856049,p10294850855873,p10294850680801,p10294850853451,p10294850853907,p10294850855297,True.intro⟩ (by decide +kernel)

theorem span3208559 {m : ℕ} (lo : 3208559 ≤ m) (hi : m < 3208573) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208559
  · simpa only [same] using at3208559
  · exact False.elim (no_prime_in_gap (start:=3208560) (ds:=[2,71,2,3,2,5,2,53,2,3,2,167,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
