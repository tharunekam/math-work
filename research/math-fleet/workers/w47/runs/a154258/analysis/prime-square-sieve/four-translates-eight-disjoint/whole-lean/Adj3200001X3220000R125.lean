import AdjacentEightKernel
import Adj3200001X3220000P308
import Adj3200001X3220000P309

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3218207 : List Entry := [⟨2,4,2,10356856294847⟩,⟨3,2,6,10356856294787⟩,⟨11,16,3,10356856293869⟩,⟨27,9,5,10356856294817⟩,⟨2,7,7,10356856294669⟩,⟨3,11,9,10356856293607⟩,⟨11,15,8,10356856293809⟩,⟨27,12,4,10356856294723⟩]
private theorem at3218207 : Packed 3218207 :=
  packed_of_table table3218207 (by decide +kernel) ⟨p10356856294847,p10356856294787,p10356856293869,p10356856294817,p10356856294669,p10356856293607,p10356856293809,p10356856294723,True.intro⟩ (by decide +kernel)

theorem span3218207 {m : ℕ} (lo : 3218207 ≤ m) (hi : m < 3218209) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218207
  · simpa only [same] using at3218207
  · exact False.elim (no_prime_in_gap (start:=3218208) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3218209 : List Entry := [⟨2,7,4,10356869167661⟩,⟨3,3,5,10356869167657⟩,⟨11,8,6,10356869167607⟩,⟨27,6,7,10356869167531⟩,⟨2,10,8,10356869167187⟩,⟨3,21,2,10356869156737⟩,⟨11,4,9,10356869166533⟩,⟨27,9,11,10356869159753⟩]
private theorem at3218209 : Packed 3218209 :=
  packed_of_table table3218209 (by decide +kernel) ⟨p10356869167661,p10356869167657,p10356869167607,p10356869167531,p10356869167187,p10356869156737,p10356869166533,p10356869159753,True.intro⟩ (by decide +kernel)

theorem span3218209 {m : ℕ} (lo : 3218209 ≤ m) (hi : m < 3218221) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218209
  · simpa only [same] using at3218209
  · exact False.elim (no_prime_in_gap (start:=3218210) (ds:=[2,3,2,41,2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3218221 : List Entry := [⟨2,5,4,10356946404829⟩,⟨3,11,6,10356946404691⟩,⟨11,9,5,10356946404793⟩,⟨27,12,8,10356946404283⟩,⟨2,10,2,10356946404787⟩,⟨3,18,7,10356946402091⟩,⟨11,20,9,10356946396931⟩,⟨27,4,12,10356946384129⟩]
private theorem at3218221 : Packed 3218221 :=
  packed_of_table table3218221 (by decide +kernel) ⟨p10356946404829,p10356946404691,p10356946404793,p10356946404283,p10356946404787,p10356946402091,p10356946396931,p10356946384129,True.intro⟩ (by decide +kernel)

theorem span3218221 {m : ℕ} (lo : 3218221 ≤ m) (hi : m < 3218227) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218221
  · simpa only [same] using at3218221
  · exact False.elim (no_prime_in_gap (start:=3218222) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3218227 : List Entry := [⟨2,23,5,10356984994849⟩,⟨3,11,9,10356985022287⟩,⟨11,6,4,10356985023523⟩,⟨27,3,8,10356985023113⟩,⟨2,4,13,10356984969239⟩,⟨3,25,3,10356984948503⟩,⟨11,24,11,10356984969251⟩,⟨27,18,2,10356985020971⟩]
private theorem at3218227 : Packed 3218227 :=
  packed_of_table table3218227 (by decide +kernel) ⟨p10356984994849,p10356985022287,p10356985023523,p10356985023113,p10356984969239,p10356984948503,p10356984969251,p10356985020971,True.intro⟩ (by decide +kernel)

theorem span3218227 {m : ℕ} (lo : 3218227 ≤ m) (hi : m < 3218233) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218227
  · simpa only [same] using at3218227
  · exact False.elim (no_prime_in_gap (start:=3218228) (ds:=[2,3,2,47,2]) (by decide +kernel) (by omega) hi prime)

private def table3218233 : List Entry := [⟨2,10,10,10357023639211⟩,⟨3,14,6,10357023641851⟩,⟨11,6,4,10357023642283⟩,⟨27,13,9,10357023640927⟩,⟨2,4,11,10357023634367⟩,⟨3,3,8,10357023641849⟩,⟨11,9,5,10357023642241⟩,⟨27,22,3,10357023624601⟩]
private theorem at3218233 : Packed 3218233 :=
  packed_of_table table3218233 (by decide +kernel) ⟨p10357023639211,p10357023641851,p10357023642283,p10357023640927,p10357023634367,p10357023641849,p10357023642241,p10357023624601,True.intro⟩ (by decide +kernel)

theorem span3218233 {m : ℕ} (lo : 3218233 ≤ m) (hi : m < 3218261) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218233
  · simpa only [same] using at3218233
  · exact False.elim (no_prime_in_gap (start:=3218234) (ds:=[2,3,2,11,2,19,2,3,2,7,2,5,2,3,2,43,2,149,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218261 : List Entry := [⟨2,14,4,10357203863737⟩,⟨3,17,6,10357203862463⟩,⟨11,16,3,10357203863141⟩,⟨27,5,9,10357203862987⟩,⟨2,2,11,10357203856201⟩,⟨3,6,14,10357203721987⟩,⟨11,18,5,10357203861523⟩,⟨27,24,8,10357203817339⟩]
private theorem at3218261 : Packed 3218261 :=
  packed_of_table table3218261 (by decide +kernel) ⟨p10357203863737,p10357203862463,p10357203863141,p10357203862987,p10357203856201,p10357203721987,p10357203861523,p10357203817339,True.intro⟩ (by decide +kernel)

theorem span3218261 {m : ℕ} (lo : 3218261 ≤ m) (hi : m < 3218279) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218261
  · simpa only [same] using at3218261
  · exact False.elim (no_prime_in_gap (start:=3218262) (ds:=[2,151,2,3,2,13,2,761,2,3,2,59,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218279 : List Entry := [⟨2,4,2,10357319721839⟩,⟨3,3,7,10357319721673⟩,⟨11,2,6,10357319721787⟩,⟨27,14,3,10357319721487⟩,⟨2,7,8,10357319721389⟩,⟨3,15,5,10357319721209⟩,⟨11,10,9,10357319720641⟩,⟨27,18,11,10357319711363⟩]
private theorem at3218279 : Packed 3218279 :=
  packed_of_table table3218279 (by decide +kernel) ⟨p10357319721839,p10357319721673,p10357319721787,p10357319721487,p10357319721389,p10357319721209,p10357319720641,p10357319711363,True.intro⟩ (by decide +kernel)

theorem span3218279 {m : ℕ} (lo : 3218279 ≤ m) (hi : m < 3218311) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218279
  · simpa only [same] using at3218279
  · exact False.elim (no_prime_in_gap (start:=3218280) (ds:=[2,11,2,3,2,5,2,17,2,3,2,701,2,13,2,3,2,37,2,7,2,3,2,11,2,5,2,3,2,439,2]) (by decide +kernel) (by omega) hi prime)

private def table3218311 : List Entry := [⟨2,13,8,10357525692049⟩,⟨3,18,7,10357525689971⟩,⟨11,23,3,10357525664071⟩,⟨27,14,6,10357525692307⟩,⟨2,4,11,10357525684799⟩,⟨3,22,12,10357525654277⟩,⟨11,28,15,10357525002821⟩,⟨27,5,9,10357525691587⟩]
private theorem at3218311 : Packed 3218311 :=
  packed_of_table table3218311 (by decide +kernel) ⟨p10357525692049,p10357525689971,p10357525664071,p10357525692307,p10357525684799,p10357525654277,p10357525002821,p10357525691587,True.intro⟩ (by decide +kernel)

theorem span3218311 {m : ℕ} (lo : 3218311 ≤ m) (hi : m < 3218317) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218311
  · simpa only [same] using at3218311
  · exact False.elim (no_prime_in_gap (start:=3218312) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3218317 : List Entry := [⟨2,5,4,10357564312477⟩,⟨3,6,2,10357564312483⟩,⟨11,15,8,10357564311449⟩,⟨27,13,3,10357564312279⟩,⟨2,2,7,10357564312321⟩,⟨3,11,6,10357564312339⟩,⟨11,20,9,10357564304579⟩,⟨27,3,10,10357564309489⟩]
private theorem at3218317 : Packed 3218317 :=
  packed_of_table table3218317 (by decide +kernel) ⟨p10357564312477,p10357564312483,p10357564311449,p10357564312279,p10357564312321,p10357564312339,p10357564304579,p10357564309489,True.intro⟩ (by decide +kernel)

theorem span3218317 {m : ℕ} (lo : 3218317 ≤ m) (hi : m < 3218323) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218317
  · simpa only [same] using at3218317
  · exact False.elim (no_prime_in_gap (start:=3218318) (ds:=[2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3218323 : List Entry := [⟨2,10,10,10357602929251⟩,⟨3,9,5,10357602932273⟩,⟨11,17,3,10357602930739⟩,⟨27,11,6,10357602932203⟩,⟨2,23,2,10357602903673⟩,⟨3,15,7,10357602931553⟩,⟨11,2,12,10357602911603⟩,⟨27,13,9,10357602930967⟩]
private theorem at3218323 : Packed 3218323 :=
  packed_of_table table3218323 (by decide +kernel) ⟨p10357602929251,p10357602932273,p10357602930739,p10357602932203,p10357602903673,p10357602931553,p10357602911603,p10357602930967,True.intro⟩ (by decide +kernel)

theorem span3218323 {m : ℕ} (lo : 3218323 ≤ m) (hi : m < 3218357) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218323
  · simpa only [same] using at3218323
  · exact False.elim (no_prime_in_gap (start:=3218324) (ds:=[2,3,2,7,2,89,2,3,2,29,2,5,2,3,2,419,2,7,2,3,2,5,2,11,2,3,2,73,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
