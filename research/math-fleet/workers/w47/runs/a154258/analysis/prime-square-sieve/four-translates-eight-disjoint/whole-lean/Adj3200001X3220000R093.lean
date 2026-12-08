import AdjacentEightKernel
import Adj3200001X3220000P281
import Adj3200001X3220000P282

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3213689 : List Entry := [⟨2,14,4,10327796988337⟩,⟨3,3,8,10327796988281⟩,⟨11,9,7,10327796988529⟩,⟨27,5,6,10327796988679⟩,⟨2,2,10,10327796985697⟩,⟨3,11,9,10327796987479⟩,⟨11,15,2,10327796988121⟩,⟨27,19,3,10327796984563⟩]
private theorem at3213689 : Packed 3213689 :=
  packed_of_table table3213689 (by decide +kernel) ⟨p10327796988337,p10327796988281,p10327796988529,p10327796988679,p10327796985697,p10327796987479,p10327796988121,p10327796984563,True.intro⟩ (by decide +kernel)

theorem span3213689 {m : ℕ} (lo : 3213689 ≤ m) (hi : m < 3213737) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213689
  · simpa only [same] using at3213689
  · exact False.elim (no_prime_in_gap (start:=3213690) (ds:=[2,13,2,3,2,5,2,17,2,3,2,89,2,41,2,3,2,7,2,37,2,3,2,487,2,5,2,3,2,47,2,7,2,3,2,5,2,11,2,3,2,17,2,151,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213737 : List Entry := [⟨2,7,7,10328105504989⟩,⟨3,15,5,10328105504537⟩,⟨11,20,3,10328105498411⟩,⟨27,16,12,10328105483473⟩,⟨2,11,8,10328105504641⟩,⟨3,17,9,10328105502419⟩,⟨11,9,13,10328105450857⟩,⟨27,24,4,10328105458819⟩]
private theorem at3213737 : Packed 3213737 :=
  packed_of_table table3213737 (by decide +kernel) ⟨p10328105504989,p10328105504537,p10328105498411,p10328105483473,p10328105504641,p10328105502419,p10328105450857,p10328105458819,True.intro⟩ (by decide +kernel)

theorem span3213737 {m : ℕ} (lo : 3213737 ≤ m) (hi : m < 3213757) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213737
  · simpa only [same] using at3213737
  · exact False.elim (no_prime_in_gap (start:=3213738) (ds:=[2,31,2,3,2,13,2,5,2,3,2,7,2,29,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3213757 : List Entry := [⟨2,2,7,10328234054881⟩,⟨3,5,3,10328234055043⟩,⟨11,15,2,10328234054449⟩,⟨27,11,9,10328234053831⟩,⟨2,7,10,10328234052013⟩,⟨3,6,8,10328234054603⟩,⟨11,19,12,10328234030143⟩,⟨27,18,11,10328234044571⟩]
private theorem at3213757 : Packed 3213757 :=
  packed_of_table table3213757 (by decide +kernel) ⟨p10328234054881,p10328234055043,p10328234054449,p10328234053831,p10328234052013,p10328234054603,p10328234030143,p10328234044571,True.intro⟩ (by decide +kernel)

theorem span3213757 {m : ℕ} (lo : 3213757 ≤ m) (hi : m < 3213773) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213757
  · simpa only [same] using at3213757
  · exact False.elim (no_prime_in_gap (start:=3213758) (ds:=[2,3,2,53,2,7,2,3,2,23,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213773 : List Entry := [⟨2,2,8,10328336895089⟩,⟨3,5,6,10328336895463⟩,⟨11,15,7,10328336894761⟩,⟨27,3,10,10328336892529⟩,⟨2,20,5,10328336888741⟩,⟨3,19,3,10328336891347⟩,⟨11,24,13,10328336794883⟩,⟨27,21,4,10328336884601⟩]
private theorem at3213773 : Packed 3213773 :=
  packed_of_table table3213773 (by decide +kernel) ⟨p10328336895089,p10328336895463,p10328336894761,p10328336892529,p10328336888741,p10328336891347,p10328336794883,p10328336884601,True.intro⟩ (by decide +kernel)

theorem span3213773 {m : ℕ} (lo : 3213773 ≤ m) (hi : m < 3213779) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213773
  · simpa only [same] using at3213773
  · exact False.elim (no_prime_in_gap (start:=3213774) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213779 : List Entry := [⟨2,2,5,10328375460817⟩,⟨3,7,3,10328375460827⟩,⟨11,3,8,10328375460409⟩,⟨27,14,6,10328375460427⟩,⟨2,10,2,10328375460787⟩,⟨3,12,4,10328375460691⟩,⟨11,9,13,10328375406529⟩,⟨27,15,7,10328375460089⟩]
private theorem at3213779 : Packed 3213779 :=
  packed_of_table table3213779 (by decide +kernel) ⟨p10328375460817,p10328375460827,p10328375460409,p10328375460427,p10328375460787,p10328375460691,p10328375406529,p10328375460089,True.intro⟩ (by decide +kernel)

theorem span3213779 {m : ℕ} (lo : 3213779 ≤ m) (hi : m < 3213803) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213779
  · simpa only [same] using at3213779
  · exact False.elim (no_prime_in_gap (start:=3213780) (ds:=[2,149,2,3,2,5,2,1447,2,3,2,7,2,11,2,3,2,281,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213803 : List Entry := [⟨2,4,5,10328529722783⟩,⟨3,14,3,10328529722431⟩,⟨11,12,7,10328529722507⟩,⟨27,5,6,10328529722767⟩,⟨2,2,8,10328529722369⟩,⟨3,15,2,10328529722201⟩,⟨11,18,4,10328529720227⟩,⟨27,3,11,10328529714913⟩]
private theorem at3213803 : Packed 3213803 :=
  packed_of_table table3213803 (by decide +kernel) ⟨p10328529722783,p10328529722431,p10328529722507,p10328529722767,p10328529722369,p10328529722201,p10328529720227,p10328529714913,True.intro⟩ (by decide +kernel)

theorem span3213803 {m : ℕ} (lo : 3213803 ≤ m) (hi : m < 3213811) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213803
  · simpa only [same] using at3213803
  · exact False.elim (no_prime_in_gap (start:=3213804) (ds:=[2,5,2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private def table3213811 : List Entry := [⟨2,13,4,10328581143481⟩,⟨3,11,6,10328581143571⟩,⟨11,15,2,10328581143121⟩,⟨27,14,3,10328581143367⟩,⟨2,20,5,10328581136933⟩,⟨3,8,12,10328581122967⟩,⟨11,4,9,10328581142573⟩,⟨27,12,8,10328581143163⟩]
private theorem at3213811 : Packed 3213811 :=
  packed_of_table table3213811 (by decide +kernel) ⟨p10328581143481,p10328581143571,p10328581143121,p10328581143367,p10328581136933,p10328581122967,p10328581142573,p10328581143163,True.intro⟩ (by decide +kernel)

theorem span3213811 {m : ℕ} (lo : 3213811 ≤ m) (hi : m < 3213827) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213811
  · simpa only [same] using at3213811
  · exact False.elim (no_prime_in_gap (start:=3213812) (ds:=[2,3,2,5,2,1367,2,3,2,13,2,131,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213827 : List Entry := [⟨2,4,5,10328683985903⟩,⟨3,14,3,10328683985551⟩,⟨11,15,8,10328683984889⟩,⟨27,11,6,10328683985803⟩,⟨2,7,10,10328683982893⟩,⟨3,13,9,10328683984543⟩,⟨11,18,4,10328683983347⟩,⟨27,3,11,10328683978033⟩]
private theorem at3213827 : Packed 3213827 :=
  packed_of_table table3213827 (by decide +kernel) ⟨p10328683985903,p10328683985551,p10328683984889,p10328683985803,p10328683982893,p10328683984543,p10328683983347,p10328683978033,True.intro⟩ (by decide +kernel)

theorem span3213827 {m : ℕ} (lo : 3213827 ≤ m) (hi : m < 3213829) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213827
  · simpa only [same] using at3213827
  · exact False.elim (no_prime_in_gap (start:=3213828) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3213829 : List Entry := [⟨2,2,5,10328696841217⟩,⟨3,9,2,10328696841209⟩,⟨11,15,8,10328696840201⟩,⟨27,17,6,10328696839607⟩,⟨2,10,4,10328696841179⟩,⟨3,6,10,10328696838211⟩,⟨11,20,3,10328696834483⟩,⟨27,8,12,10328696820511⟩]
private theorem at3213829 : Packed 3213829 :=
  packed_of_table table3213829 (by decide +kernel) ⟨p10328696841217,p10328696841209,p10328696840201,p10328696839607,p10328696841179,p10328696838211,p10328696834483,p10328696820511,True.intro⟩ (by decide +kernel)

theorem span3213829 {m : ℕ} (lo : 3213829 ≤ m) (hi : m < 3213839) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213829
  · simpa only [same] using at3213829
  · exact False.elim (no_prime_in_gap (start:=3213830) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213839 : List Entry := [⟨2,2,5,10328761117897⟩,⟨3,6,7,10328761117747⟩,⟨11,10,6,10328761117813⟩,⟨27,3,10,10328761114921⟩,⟨2,22,8,10328761099771⟩,⟨3,17,9,10328761115171⟩,⟨11,15,2,10328761117321⟩,⟨27,8,12,10328761097191⟩]
private theorem at3213839 : Packed 3213839 :=
  packed_of_table table3213839 (by decide +kernel) ⟨p10328761117897,p10328761117747,p10328761117813,p10328761114921,p10328761099771,p10328761115171,p10328761117321,p10328761097191,True.intro⟩ (by decide +kernel)

theorem span3213839 {m : ℕ} (lo : 3213839 ≤ m) (hi : m < 3213851) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213839
  · simpa only [same] using at3213839
  · exact False.elim (no_prime_in_gap (start:=3213840) (ds:=[2,691,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
