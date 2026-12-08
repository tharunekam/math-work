import AdjacentEightKernel
import Adj3200001X3220000P277
import Adj3200001X3220000P278

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3212753 : List Entry := [⟨2,7,4,10321781838989⟩,⟨3,11,9,10321781837767⟩,⟨11,15,7,10321781838241⟩,⟨27,18,5,10321781836427⟩,⟨2,10,10,10321781835931⟩,⟨3,3,11,10321781831089⟩,⟨11,16,3,10321781838029⟩,⟨27,22,6,10321781821261⟩]
private theorem at3212753 : Packed 3212753 :=
  packed_of_table table3212753 (by decide +kernel) ⟨p10321781838989,p10321781837767,p10321781838241,p10321781836427,p10321781835931,p10321781831089,p10321781838029,p10321781821261,True.intro⟩ (by decide +kernel)

theorem span3212753 {m : ℕ} (lo : 3212753 ≤ m) (hi : m < 3212777) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212753
  · simpa only [same] using at3212753
  · exact False.elim (no_prime_in_gap (start:=3212754) (ds:=[2,5,2,3,2,11,2,223,2,3,2,5,2,19,2,3,2,241,2,1109,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212777 : List Entry := [⟨2,7,4,10321936051709⟩,⟨3,6,5,10321936051699⟩,⟨11,15,7,10321936050961⟩,⟨27,11,3,10321936051663⟩,⟨2,17,8,10321936049693⟩,⟨3,13,9,10321936050343⟩,⟨11,2,12,10321936031003⟩,⟨27,21,2,10321936040809⟩]
private theorem at3212777 : Packed 3212777 :=
  packed_of_table table3212777 (by decide +kernel) ⟨p10321936051709,p10321936051699,p10321936050961,p10321936051663,p10321936049693,p10321936050343,p10321936031003,p10321936040809,True.intro⟩ (by decide +kernel)

theorem span3212777 {m : ℕ} (lo : 3212777 ≤ m) (hi : m < 3212791) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212777
  · simpa only [same] using at3212777
  · exact False.elim (no_prime_in_gap (start:=3212778) (ds:=[2,17,2,3,2,7,2,5,2,3,2,523,2]) (by decide +kernel) (by omega) hi prime)

private def table3212791 : List Entry := [⟨2,7,4,10322026009661⟩,⟨3,6,5,10322026009651⟩,⟨11,3,8,10322026009249⟩,⟨27,10,3,10322026009649⟩,⟨2,16,7,10322026008527⟩,⟨3,2,6,10322026009619⟩,⟨11,4,9,10322026008533⟩,⟨27,15,10,10322026006073⟩]
private theorem at3212791 : Packed 3212791 :=
  packed_of_table table3212791 (by decide +kernel) ⟨p10322026009661,p10322026009651,p10322026009249,p10322026009649,p10322026008527,p10322026009619,p10322026008533,p10322026006073,True.intro⟩ (by decide +kernel)

theorem span3212791 {m : ℕ} (lo : 3212791 ≤ m) (hi : m < 3212819) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212791
  · simpa only [same] using at3212791
  · exact False.elim (no_prime_in_gap (start:=3212792) (ds:=[2,3,2,5,2,7,2,3,2,23,2,11,2,3,2,13,2,31,2,3,2,17,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212819 : List Entry := [⟨2,5,4,10322205926749⟩,⟨3,2,6,10322205926699⟩,⟨11,18,2,10322205924187⟩,⟨27,11,9,10322205925543⟩,⟨2,7,7,10322205926581⟩,⟨3,19,3,10322205922579⟩,⟨11,24,5,10322205880379⟩,⟨27,3,10,10322205923761⟩]
private theorem at3212819 : Packed 3212819 :=
  packed_of_table table3212819 (by decide +kernel) ⟨p10322205926749,p10322205926699,p10322205924187,p10322205925543,p10322205926581,p10322205922579,p10322205880379,p10322205923761,True.intro⟩ (by decide +kernel)

theorem span3212819 {m : ℕ} (lo : 3212819 ≤ m) (hi : m < 3212849) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212819
  · simpa only [same] using at3212819
  · exact False.elim (no_prime_in_gap (start:=3212820) (ds:=[2,37,2,3,2,5,2,151,2,3,2,43,2,13,2,3,2,233,2,7,2,3,2,19,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212849 : List Entry := [⟨2,10,2,10322398696747⟩,⟨3,2,6,10322398696739⟩,⟨11,15,8,10322398695761⟩,⟨27,13,3,10322398696591⟩,⟨2,17,5,10322398695181⟩,⟨3,3,7,10322398696633⟩,⟨11,7,9,10322398695643⟩,⟨27,9,10,10322398693769⟩]
private theorem at3212849 : Packed 3212849 :=
  packed_of_table table3212849 (by decide +kernel) ⟨p10322398696747,p10322398696739,p10322398695761,p10322398696591,p10322398695181,p10322398696633,p10322398695643,p10322398693769,True.intro⟩ (by decide +kernel)

theorem span3212849 {m : ℕ} (lo : 3212849 ≤ m) (hi : m < 3212857) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212849
  · simpa only [same] using at3212849
  · exact False.elim (no_prime_in_gap (start:=3212850) (ds:=[2,67,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3212857 : List Entry := [⟨2,11,4,10322450102353⟩,⟨3,14,3,10322450102071⟩,⟨11,13,12,10322450081491⟩,⟨27,7,6,10322450102399⟩,⟨2,10,10,10322450099371⟩,⟨3,23,9,10322450072639⟩,⟨11,9,13,10322450048137⟩,⟨27,15,7,10322450101697⟩]
private theorem at3212857 : Packed 3212857 :=
  packed_of_table table3212857 (by decide +kernel) ⟨p10322450102353,p10322450102071,p10322450081491,p10322450102399,p10322450099371,p10322450072639,p10322450048137,p10322450101697,True.intro⟩ (by decide +kernel)

theorem span3212857 {m : ℕ} (lo : 3212857 ≤ m) (hi : m < 3212861) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212857
  · simpa only [same] using at3212857
  · exact False.elim (no_prime_in_gap (start:=3212858) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212861 : List Entry := [⟨2,10,4,10322475805259⟩,⟨3,3,5,10322475805297⟩,⟨11,9,7,10322475805129⟩,⟨27,5,9,10322475804187⟩,⟨2,2,10,10322475802297⟩,⟨3,11,3,10322475805231⟩,⟨11,18,2,10322475802747⟩,⟨27,17,6,10322475803687⟩]
private theorem at3212861 : Packed 3212861 :=
  packed_of_table table3212861 (by decide +kernel) ⟨p10322475805259,p10322475805297,p10322475805129,p10322475804187,p10322475802297,p10322475805231,p10322475802747,p10322475803687,True.intro⟩ (by decide +kernel)

theorem span3212861 {m : ℕ} (lo : 3212861 ≤ m) (hi : m < 3212863) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212861
  · simpa only [same] using at3212861
  · exact False.elim (no_prime_in_gap (start:=3212862) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3212863 : List Entry := [⟨2,5,4,10322488656757⟩,⟨3,18,2,10322488654187⟩,⟨11,9,5,10322488656721⟩,⟨27,11,3,10322488656703⟩,⟨2,23,10,10322488625089⟩,⟨3,17,9,10322488654019⟩,⟨11,10,6,10322488656661⟩,⟨27,15,14,10322488514057⟩]
private theorem at3212863 : Packed 3212863 :=
  packed_of_table table3212863 (by decide +kernel) ⟨p10322488656757,p10322488654187,p10322488656721,p10322488656703,p10322488625089,p10322488654019,p10322488656661,p10322488514057,True.intro⟩ (by decide +kernel)

theorem span3212863 {m : ℕ} (lo : 3212863 ≤ m) (hi : m < 3212927) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212863
  · simpa only [same] using at3212863
  · exact False.elim (no_prime_in_gap (start:=3212864) (ds:=[2,3,2,7,2,11,2,3,2,47,2,5,2,3,2,103,2,7,2,3,2,5,2,149,2,3,2,11,2,23,2,3,2,211,2,283,2,3,2,1123,2,5,2,3,2,7,2,13,2,3,2,5,2,43,2,3,2,397,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212927 : List Entry := [⟨2,10,5,10322899907251⟩,⟨3,12,4,10322899907179⟩,⟨11,15,2,10322899906729⟩,⟨27,9,7,10322899907153⟩,⟨2,11,8,10322899906801⟩,⟨3,5,12,10322899886591⟩,⟨11,16,3,10322899906349⟩,⟨27,6,10,10322899904323⟩]
private theorem at3212927 : Packed 3212927 :=
  packed_of_table table3212927 (by decide +kernel) ⟨p10322899907251,p10322899907179,p10322899906729,p10322899907153,p10322899906801,p10322899886591,p10322899906349,p10322899904323,True.intro⟩ (by decide +kernel)

theorem span3212927 {m : ℕ} (lo : 3212927 ≤ m) (hi : m < 3212947) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212927
  · simpa only [same] using at3212927
  · exact False.elim (no_prime_in_gap (start:=3212928) (ds:=[2,113,2,3,2,31,2,5,2,3,2,23,2,311,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3212947 : List Entry := [⟨2,23,5,10323028396129⟩,⟨3,9,10,10323028421753⟩,⟨11,10,6,10323028424701⟩,⟨27,19,9,10323028419499⟩,⟨2,4,13,10323028370519⟩,⟨3,29,3,10323027910579⟩,⟨11,15,7,10323028424041⟩,⟨27,24,4,10323028378459⟩]
private theorem at3212947 : Packed 3212947 :=
  packed_of_table table3212947 (by decide +kernel) ⟨p10323028396129,p10323028421753,p10323028424701,p10323028419499,p10323028370519,p10323027910579,p10323028424041,p10323028378459,True.intro⟩ (by decide +kernel)

theorem span3212947 {m : ℕ} (lo : 3212947 ≤ m) (hi : m < 3212953) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212947
  · simpa only [same] using at3212947
  · exact False.elim (no_prime_in_gap (start:=3212948) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
