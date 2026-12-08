import AdjacentEightKernel
import Adj3200001X3220000P220
import Adj3200001X3220000P221

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3202687 : List Entry := [⟨2,4,5,10257204019943⟩,⟨3,18,2,10257204017387⟩,⟨11,10,3,10257204019921⟩,⟨27,12,8,10257204019411⟩,⟨2,11,4,10257204019873⟩,⟨3,22,6,10257204002197⟩,⟨11,15,7,10257204019201⟩,⟨27,9,10,10257204016937⟩]
private theorem at3202687 : Packed 3202687 :=
  packed_of_table table3202687 (by decide +kernel) ⟨p10257204019943,p10257204017387,p10257204019921,p10257204019411,p10257204019873,p10257204002197,p10257204019201,p10257204016937,True.intro⟩ (by decide +kernel)

theorem span3202687 {m : ℕ} (lo : 3202687 ≤ m) (hi : m < 3202691) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202687
  · simpa only [same] using at3202687
  · exact False.elim (no_prime_in_gap (start:=3202688) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202691 : List Entry := [⟨2,14,4,10257229641097⟩,⟨3,2,6,10257229641419⟩,⟨11,3,8,10257229641049⟩,⟨27,9,10,10257229638449⟩,⟨2,20,7,10257229634549⟩,⟨3,11,3,10257229641391⟩,⟨11,18,5,10257229638883⟩,⟨27,21,2,10257229630561⟩]
private theorem at3202691 : Packed 3202691 :=
  packed_of_table table3202691 (by decide +kernel) ⟨p10257229641097,p10257229641419,p10257229641049,p10257229638449,p10257229634549,p10257229641391,p10257229638883,p10257229630561,True.intro⟩ (by decide +kernel)

theorem span3202691 {m : ℕ} (lo : 3202691 ≤ m) (hi : m < 3202709) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202691
  · simpa only [same] using at3202691
  · exact False.elim (no_prime_in_gap (start:=3202692) (ds:=[2,13,2,3,2,19,2,139,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202709 : List Entry := [⟨2,8,5,10257344938637⟩,⟨3,11,6,10257344938531⟩,⟨11,15,4,10257344938073⟩,⟨27,18,2,10257344936123⟩,⟨2,2,7,10257344938513⟩,⟨3,13,3,10257344938447⟩,⟨11,4,9,10257344937533⟩,⟨27,3,10,10257344935681⟩]
private theorem at3202709 : Packed 3202709 :=
  packed_of_table table3202709 (by decide +kernel) ⟨p10257344938637,p10257344938531,p10257344938073,p10257344936123,p10257344938513,p10257344938447,p10257344937533,p10257344935681,True.intro⟩ (by decide +kernel)

theorem span3202709 {m : ℕ} (lo : 3202709 ≤ m) (hi : m < 3202723) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202709
  · simpa only [same] using at3202709
  · exact False.elim (no_prime_in_gap (start:=3202710) (ds:=[2,283,2,3,2,5,2,7,2,3,2,47,2]) (by decide +kernel) (by omega) hi prime)

private def table3202723 : List Entry := [⟨2,4,2,10257434614727⟩,⟨3,6,8,10257434614283⟩,⟨11,9,4,10257434614697⟩,⟨27,11,9,10257434613511⟩,⟨2,16,10,10257434610719⟩,⟨3,17,3,10257434613131⟩,⟨11,23,12,10257434565347⟩,⟨27,18,5,10257434612147⟩]
private theorem at3202723 : Packed 3202723 :=
  packed_of_table table3202723 (by decide +kernel) ⟨p10257434614727,p10257434614283,p10257434614697,p10257434613511,p10257434610719,p10257434613131,p10257434565347,p10257434612147,True.intro⟩ (by decide +kernel)

theorem span3202723 {m : ℕ} (lo : 3202723 ≤ m) (hi : m < 3202733) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202723
  · simpa only [same] using at3202723
  · exact False.elim (no_prime_in_gap (start:=3202724) (ds:=[2,3,2,11,2,73,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202733 : List Entry := [⟨2,11,4,10257498669193⟩,⟨3,6,8,10257498668843⟩,⟨11,9,7,10257498669097⟩,⟨27,18,2,10257498666731⟩,⟨2,16,5,10257498668279⟩,⟨3,13,9,10257498667903⟩,⟨11,2,12,10257498648563⟩,⟨27,19,3,10257498665131⟩]
private theorem at3202733 : Packed 3202733 :=
  packed_of_table table3202733 (by decide +kernel) ⟨p10257498669193,p10257498668843,p10257498669097,p10257498666731,p10257498668279,p10257498667903,p10257498648563,p10257498665131,True.intro⟩ (by decide +kernel)

theorem span3202733 {m : ℕ} (lo : 3202733 ≤ m) (hi : m < 3202741) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202733
  · simpa only [same] using at3202733
  · exact False.elim (no_prime_in_gap (start:=3202734) (ds:=[2,5,2,3,2,71,2]) (by decide +kernel) (by omega) hi prime)

private def table3202741 : List Entry := [⟨2,2,7,10257549912913⟩,⟨3,3,4,10257549913073⟩,⟨11,18,2,10257549910507⟩,⟨27,9,5,10257549913049⟩,⟨2,8,10,10257549910037⟩,⟨3,7,3,10257549913067⟩,⟨11,15,11,10257549904561⟩,⟨27,10,6,10257549912989⟩]
private theorem at3202741 : Packed 3202741 :=
  packed_of_table table3202741 (by decide +kernel) ⟨p10257549912913,p10257549913073,p10257549910507,p10257549913049,p10257549910037,p10257549913067,p10257549904561,p10257549912989,True.intro⟩ (by decide +kernel)

theorem span3202741 {m : ℕ} (lo : 3202741 ≤ m) (hi : m < 3202753) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202741
  · simpa only [same] using at3202741
  · exact False.elim (no_prime_in_gap (start:=3202742) (ds:=[2,3,2,5,2,109,2,3,2,1607,2]) (by decide +kernel) (by omega) hi prime)

private def table3202753 : List Entry := [⟨2,7,7,10257626778829⟩,⟨3,5,3,10257626779003⟩,⟨11,9,5,10257626778961⟩,⟨27,6,10,10257626776003⟩,⟨2,13,4,10257626778769⟩,⟨3,14,9,10257626777479⟩,⟨11,3,8,10257626778577⟩,⟨27,4,12,10257626758297⟩]
private theorem at3202753 : Packed 3202753 :=
  packed_of_table table3202753 (by decide +kernel) ⟨p10257626778829,p10257626779003,p10257626778961,p10257626776003,p10257626778769,p10257626777479,p10257626778577,p10257626758297,True.intro⟩ (by decide +kernel)

theorem span3202753 {m : ℕ} (lo : 3202753 ≤ m) (hi : m < 3202763) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202753
  · simpa only [same] using at3202753
  · exact False.elim (no_prime_in_gap (start:=3202754) (ds:=[2,3,2,37,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202763 : List Entry := [⟨2,7,7,10257690833989⟩,⟨3,15,2,10257690833561⟩,⟨11,9,4,10257690834137⟩,⟨27,3,10,10257690831169⟩,⟨2,23,5,10257690805489⟩,⟨3,11,9,10257690832927⟩,⟨11,10,3,10257690834121⟩,⟨27,19,6,10257690829951⟩]
private theorem at3202763 : Packed 3202763 :=
  packed_of_table table3202763 (by decide +kernel) ⟨p10257690833989,p10257690833561,p10257690834137,p10257690831169,p10257690805489,p10257690832927,p10257690834121,p10257690829951,True.intro⟩ (by decide +kernel)

theorem span3202763 {m : ℕ} (lo : 3202763 ≤ m) (hi : m < 3202777) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202763
  · simpa only [same] using at3202763
  · exact False.elim (no_prime_in_gap (start:=3202764) (ds:=[2,5,2,3,2,43,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3202777 : List Entry := [⟨2,7,2,10257780511717⟩,⟨3,14,3,10257780511351⟩,⟨11,15,7,10257780510961⟩,⟨27,5,6,10257780511687⟩,⟨2,16,10,10257780507719⟩,⟨3,9,13,10257780457409⟩,⟨11,10,9,10257780510529⟩,⟨27,12,4,10257780511603⟩]
private theorem at3202777 : Packed 3202777 :=
  packed_of_table table3202777 (by decide +kernel) ⟨p10257780511717,p10257780511351,p10257780510961,p10257780511687,p10257780507719,p10257780457409,p10257780510529,p10257780511603,True.intro⟩ (by decide +kernel)

theorem span3202777 {m : ℕ} (lo : 3202777 ≤ m) (hi : m < 3202799) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202777
  · simpa only [same] using at3202777
  · exact False.elim (no_prime_in_gap (start:=3202778) (ds:=[2,3,2,1721,2,17,2,3,2,7,2,29,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202799 : List Entry := [⟨2,8,5,10257921434357⟩,⟨3,11,3,10257921434311⟩,⟨11,9,10,10257921431353⟩,⟨27,6,7,10257921434251⟩,⟨2,17,4,10257921432797⟩,⟨3,13,6,10257921434107⟩,⟨11,18,11,10257921423907⟩,⟨27,7,9,10257921433259⟩]
private theorem at3202799 : Packed 3202799 :=
  packed_of_table table3202799 (by decide +kernel) ⟨p10257921434357,p10257921434311,p10257921431353,p10257921434251,p10257921432797,p10257921434107,p10257921423907,p10257921433259,True.intro⟩ (by decide +kernel)

theorem span3202799 {m : ℕ} (lo : 3202799 ≤ m) (hi : m < 3202841) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202799
  · simpa only [same] using at3202799
  · exact False.elim (no_prime_in_gap (start:=3202800) (ds:=[2,7,2,3,2,5,2,673,2,3,2,19,2,127,2,3,2,17,2,23,2,3,2,13,2,5,2,3,2,7,2,37,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
