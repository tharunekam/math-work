import AdjacentEightKernel
import Adj3200001X3220000P279
import Adj3200001X3220000P280

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3213101 : List Entry := [⟨2,10,13,10324017981859⟩,⟨3,17,9,10324018033451⟩,⟨11,16,6,10324018035161⟩,⟨27,6,7,10324018036051⟩,⟨2,26,4,10324017914801⟩,⟨3,15,10,10324018032569⟩,⟨11,12,11,10324018028147⟩,⟨27,18,2,10324018033643⟩]
private theorem at3213101 : Packed 3213101 :=
  packed_of_table table3213101 (by decide +kernel) ⟨p10324017981859,p10324018033451,p10324018035161,p10324018036051,p10324017914801,p10324018032569,p10324018028147,p10324018033643,True.intro⟩ (by decide +kernel)

theorem span3213101 {m : ℕ} (lo : 3213101 ≤ m) (hi : m < 3213127) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213101
  · simpa only [same] using at3213101
  · exact False.elim (no_prime_in_gap (start:=3213102) (ds:=[2,107,2,3,2,1721,2,19,2,3,2,29,2,5,2,3,2,7,2,661,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3213127 : List Entry := [⟨2,7,7,10324185117949⟩,⟨3,13,9,10324185116743⟩,⟨11,12,5,10324185117971⟩,⟨27,3,8,10324185117713⟩,⟨2,4,11,10324185110207⟩,⟨3,17,6,10324185116471⟩,⟨11,9,10,10324185115081⟩,⟨27,18,2,10324185115571⟩]
private theorem at3213127 : Packed 3213127 :=
  packed_of_table table3213127 (by decide +kernel) ⟨p10324185117949,p10324185116743,p10324185117971,p10324185117713,p10324185110207,p10324185116471,p10324185115081,p10324185115571,True.intro⟩ (by decide +kernel)

theorem span3213127 {m : ℕ} (lo : 3213127 ≤ m) (hi : m < 3213131) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213127
  · simpa only [same] using at3213127
  · exact False.elim (no_prime_in_gap (start:=3213128) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213131 : List Entry := [⟨2,10,4,10324210823099⟩,⟨3,6,7,10324210822987⟩,⟨11,15,5,10324210822537⟩,⟨27,2,6,10324210823123⟩,⟨2,11,8,10324210822633⟩,⟨3,17,3,10324210821563⟩,⟨11,23,9,10324210793359⟩,⟨27,9,10,10324210820129⟩]
private theorem at3213131 : Packed 3213131 :=
  packed_of_table table3213131 (by decide +kernel) ⟨p10324210823099,p10324210822987,p10324210822537,p10324210823123,p10324210822633,p10324210821563,p10324210793359,p10324210820129,True.intro⟩ (by decide +kernel)

theorem span3213131 {m : ℕ} (lo : 3213131 ≤ m) (hi : m < 3213137) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213131
  · simpa only [same] using at3213131
  · exact False.elim (no_prime_in_gap (start:=3213132) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213137 : List Entry := [⟨2,2,4,10324249380761⟩,⟨3,5,3,10324249380763⟩,⟨11,9,5,10324249380721⟩,⟨27,11,9,10324249379551⟩,⟨2,17,10,10324249376149⟩,⟨3,12,8,10324249380187⟩,⟨11,7,6,10324249380703⟩,⟨27,18,2,10324249378211⟩]
private theorem at3213137 : Packed 3213137 :=
  packed_of_table table3213137 (by decide +kernel) ⟨p10324249380761,p10324249380763,p10324249380721,p10324249379551,p10324249376149,p10324249380187,p10324249380703,p10324249378211,True.intro⟩ (by decide +kernel)

theorem span3213137 {m : ℕ} (lo : 3213137 ≤ m) (hi : m < 3213139) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213137
  · simpa only [same] using at3213137
  · exact False.elim (no_prime_in_gap (start:=3213138) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3213139 : List Entry := [⟨2,10,2,10324262233267⟩,⟨3,6,7,10324262233147⟩,⟨11,16,3,10324262232341⟩,⟨27,5,6,10324262233279⟩,⟨2,2,11,10324262225401⟩,⟨3,17,9,10324262230571⟩,⟨11,15,8,10324262232281⟩,⟨27,11,15,10324261861159⟩]
private theorem at3213139 : Packed 3213139 :=
  packed_of_table table3213139 (by decide +kernel) ⟨p10324262233267,p10324262233147,p10324262232341,p10324262233279,p10324262225401,p10324262230571,p10324262232281,p10324261861159,True.intro⟩ (by decide +kernel)

theorem span3213139 {m : ℕ} (lo : 3213139 ≤ m) (hi : m < 3213149) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213139
  · simpa only [same] using at3213139
  · exact False.elim (no_prime_in_gap (start:=3213140) (ds:=[2,3,2,569,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213149 : List Entry := [⟨2,4,2,10324326496199⟩,⟨3,6,5,10324326496171⟩,⟨11,10,3,10324326496153⟩,⟨27,2,6,10324326496163⟩,⟨2,7,7,10324326496021⟩,⟨3,3,8,10324326495761⟩,⟨11,15,10,10324326492577⟩,⟨27,20,12,10324326468727⟩]
private theorem at3213149 : Packed 3213149 :=
  packed_of_table table3213149 (by decide +kernel) ⟨p10324326496199,p10324326496171,p10324326496153,p10324326496163,p10324326496021,p10324326495761,p10324326492577,p10324326468727,True.intro⟩ (by decide +kernel)

theorem span3213149 {m : ℕ} (lo : 3213149 ≤ m) (hi : m < 3213151) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213149
  · simpa only [same] using at3213149
  · exact False.elim (no_prime_in_gap (start:=3213150) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3213151 : List Entry := [⟨2,7,4,10324339348781⟩,⟨3,9,7,10324339348601⟩,⟨11,12,11,10324339340747⟩,⟨27,15,2,10324339348217⟩,⟨2,2,8,10324339348361⟩,⟨3,13,3,10324339348567⟩,⟨11,14,12,10324339327699⟩,⟨27,10,9,10324339347617⟩]
private theorem at3213151 : Packed 3213151 :=
  packed_of_table table3213151 (by decide +kernel) ⟨p10324339348781,p10324339348601,p10324339340747,p10324339348217,p10324339348361,p10324339348567,p10324339327699,p10324339347617,True.intro⟩ (by decide +kernel)

theorem span3213151 {m : ℕ} (lo : 3213151 ≤ m) (hi : m < 3213163) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213151
  · simpa only [same] using at3213151
  · exact False.elim (no_prime_in_gap (start:=3213152) (ds:=[2,3,2,5,2,1553,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3213163 : List Entry := [⟨2,4,5,10324416464543⟩,⟨3,15,2,10324416463961⟩,⟨11,2,9,10324416463423⟩,⟨27,7,6,10324416464519⟩,⟨2,25,4,10324416389537⟩,⟨3,18,10,10324416458963⟩,⟨11,17,3,10324416462979⟩,⟨27,11,12,10324416443771⟩]
private theorem at3213163 : Packed 3213163 :=
  packed_of_table table3213163 (by decide +kernel) ⟨p10324416464543,p10324416463961,p10324416463423,p10324416464519,p10324416389537,p10324416458963,p10324416462979,p10324416443771,True.intro⟩ (by decide +kernel)

theorem span3213163 {m : ℕ} (lo : 3213163 ≤ m) (hi : m < 3213233) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213163
  · simpa only [same] using at3213163
  · exact False.elim (no_prime_in_gap (start:=3213164) (ds:=[2,3,2,79,2,23,2,3,2,1609,2,5,2,3,2,83,2,31,2,3,2,5,2,17,2,3,2,37,2,191,2,3,2,13,2,11,2,3,2,7,2,5,2,3,2,1187,2,41,2,3,2,5,2,7,2,3,2,11,2,13,2,3,2,127,2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213233 : List Entry := [⟨2,7,4,10324866312269⟩,⟨3,11,6,10324866312139⟩,⟨11,2,12,10324866291563⟩,⟨27,6,11,10324866304387⟩,⟨2,4,7,10324866312119⟩,⟨3,14,3,10324866311911⟩,⟨11,15,13,10324866257401⟩,⟨27,22,9,10324866293449⟩]
private theorem at3213233 : Packed 3213233 :=
  packed_of_table table3213233 (by decide +kernel) ⟨p10324866312269,p10324866312139,p10324866291563,p10324866304387,p10324866312119,p10324866311911,p10324866257401,p10324866293449,True.intro⟩ (by decide +kernel)

theorem span3213233 {m : ℕ} (lo : 3213233 ≤ m) (hi : m < 3213239) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213233
  · simpa only [same] using at3213233
  · exact False.elim (no_prime_in_gap (start:=3213234) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213239 : List Entry := [⟨2,7,2,10324904871109⟩,⟨3,11,3,10324904871031⟩,⟨11,10,6,10324904871013⟩,⟨27,9,5,10324904871089⟩,⟨2,14,4,10324904870737⟩,⟨3,19,9,10324904865787⟩,⟨11,13,12,10324904850163⟩,⟨27,6,8,10324904870699⟩]
private theorem at3213239 : Packed 3213239 :=
  packed_of_table table3213239 (by decide +kernel) ⟨p10324904871109,p10324904871031,p10324904871013,p10324904871089,p10324904870737,p10324904865787,p10324904850163,p10324904870699,True.intro⟩ (by decide +kernel)

theorem span3213239 {m : ℕ} (lo : 3213239 ≤ m) (hi : m < 3213269) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213239
  · simpa only [same] using at3213239
  · exact False.elim (no_prime_in_gap (start:=3213240) (ds:=[2,73,2,3,2,5,2,71,2,3,2,853,2,67,2,3,2,193,2,7,2,3,2,139,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
