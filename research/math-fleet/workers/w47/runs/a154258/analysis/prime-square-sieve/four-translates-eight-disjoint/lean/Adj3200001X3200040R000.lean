import AdjacentEightKernel
import Adj3200001X3200040P001

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3200040

theorem span3200001 {m : ℕ} (lo : 3200001 ≤ m) (hi : m < 3200003) (prime : Nat.Prime m) : Packed m := by
  exact False.elim (no_prime_in_gap (start:=3200001) (ds:=[3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200003 : List Entry := [⟨2,5,4,10240019199997⟩,⟨3,11,3,10240019199919⟩,⟨11,3,8,10240019199577⟩,⟨27,9,7,10240019199833⟩,⟨2,8,2,10240019199989⟩,⟨3,18,5,10240019197403⟩,⟨11,2,9,10240019198863⟩,⟨27,15,10,10240019196401⟩]
private theorem at3200003 : Packed 3200003 :=
  packed_of_table table3200003 (by decide +kernel) ⟨p10240019199997,p10240019199919,p10240019199577,p10240019199833,p10240019199989,p10240019197403,p10240019198863,p10240019196401,True.intro⟩ (by decide +kernel)

theorem span3200003 {m : ℕ} (lo : 3200003 ≤ m) (hi : m < 3200027) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200003
  · simpa only [same] using at3200003
  · exact False.elim (no_prime_in_gap (start:=3200004) (ds:=[2,5,2,3,2,41,2,751,2,3,2,5,2,43,2,3,2,11,2,449,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200027 : List Entry := [⟨2,7,7,10240172800549⟩,⟨3,15,10,10240172797097⟩,⟨11,5,12,10240172779999⟩,⟨27,13,3,10240172800519⟩,⟨2,16,2,10240172799743⟩,⟨3,18,14,10240172656019⟩,⟨11,3,16,10240171826569⟩,⟨27,6,8,10240172800307⟩]
private theorem at3200027 : Packed 3200027 :=
  packed_of_table table3200027 (by decide +kernel) ⟨p10240172800549,p10240172797097,p10240172779999,p10240172800519,p10240172799743,p10240172656019,p10240171826569,p10240172800307,True.intro⟩ (by decide +kernel)

theorem span3200027 {m : ℕ} (lo : 3200027 ≤ m) (hi : m < 3200033) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200027
  · simpa only [same] using at3200027
  · exact False.elim (no_prime_in_gap (start:=3200028) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200033 : List Entry := [⟨2,17,5,10240211199469⟩,⟨3,12,4,10240211200939⟩,⟨11,3,8,10240211200657⟩,⟨27,9,7,10240211200913⟩,⟨2,2,13,10240211146801⟩,⟨3,14,6,10240211200651⟩,⟨11,5,12,10240211180359⟩,⟨27,13,9,10240211199727⟩]
private theorem at3200033 : Packed 3200033 :=
  packed_of_table table3200033 (by decide +kernel) ⟨p10240211199469,p10240211200939,p10240211200657,p10240211200913,p10240211146801,p10240211200651,p10240211180359,p10240211199727,True.intro⟩ (by decide +kernel)

theorem span3200033 {m : ℕ} (lo : 3200033 ≤ m) (hi : m < 3200039) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200033
  · simpa only [same] using at3200033
  · exact False.elim (no_prime_in_gap (start:=3200034) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200039 : List Entry := [⟨2,7,4,10240249601501⟩,⟨3,13,3,10240249601287⟩,⟨11,8,6,10240249601447⟩,⟨27,18,2,10240249598963⟩,⟨2,5,8,10240249601077⟩,⟨3,14,9,10240249599991⟩,⟨11,9,10,10240249598473⟩,⟨27,15,11,10240249593017⟩]
private theorem at3200039 : Packed 3200039 :=
  packed_of_table table3200039 (by decide +kernel) ⟨p10240249601501,p10240249601287,p10240249601447,p10240249598963,p10240249601077,p10240249599991,p10240249598473,p10240249593017,True.intro⟩ (by decide +kernel)

theorem span3200039 {m : ℕ} (lo : 3200039 ≤ m) (hi : m < 3200041) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200039
  · simpa only [same] using at3200039
  · exact False.elim (no_prime_in_gap (start:=3200040) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3200040
