import AdjacentEightKernel
import Adj3200001X3220000P221
import Adj3200001X3220000P222

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3202841 : List Entry := [⟨2,7,4,10258190471261⟩,⟨3,2,6,10258190471219⟩,⟨11,10,3,10258190471233⟩,⟨27,9,10,10258190468249⟩,⟨2,8,5,10258190471237⟩,⟨3,19,9,10258190465947⟩,⟨11,15,2,10258190470681⟩,⟨27,18,11,10258190460803⟩]
private theorem at3202841 : Packed 3202841 :=
  packed_of_table table3202841 (by decide +kernel) ⟨p10258190471261,p10258190471219,p10258190471233,p10258190468249,p10258190471237,p10258190465947,p10258190470681,p10258190460803,True.intro⟩ (by decide +kernel)

theorem span3202841 {m : ℕ} (lo : 3202841 ≤ m) (hi : m < 3202873) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202841
  · simpa only [same] using at3202841
  · exact False.elim (no_prime_in_gap (start:=3202842) (ds:=[2,7,2,3,2,29,2,13,2,3,2,599,2,5,2,3,2,11,2,151,2,3,2,5,2,757,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3202873 : List Entry := [⟨2,4,2,10258395454127⟩,⟨3,13,9,10258395452743⟩,⟨11,9,7,10258395453937⟩,⟨27,6,8,10258395453707⟩,⟨2,10,5,10258395454051⟩,⟨3,3,11,10258395446209⟩,⟨11,20,3,10258395447371⟩,⟨27,15,13,10258395399257⟩]
private theorem at3202873 : Packed 3202873 :=
  packed_of_table table3202873 (by decide +kernel) ⟨p10258395454127,p10258395452743,p10258395453937,p10258395453707,p10258395454051,p10258395446209,p10258395447371,p10258395399257,True.intro⟩ (by decide +kernel)

theorem span3202873 {m : ℕ} (lo : 3202873 ≤ m) (hi : m < 3202883) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202873
  · simpa only [same] using at3202873
  · exact False.elim (no_prime_in_gap (start:=3202874) (ds:=[2,3,2,1021,2,41,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202883 : List Entry := [⟨2,4,7,10258459511519⟩,⟨3,6,5,10258459511659⟩,⟨11,15,11,10258459503169⟩,⟨27,5,6,10258459511647⟩,⟨2,13,4,10258459511449⟩,⟨3,14,12,10258459490579⟩,⟨11,9,13,10258459457377⟩,⟨27,11,3,10258459511623⟩]
private theorem at3202883 : Packed 3202883 :=
  packed_of_table table3202883 (by decide +kernel) ⟨p10258459511519,p10258459511659,p10258459503169,p10258459511647,p10258459511449,p10258459490579,p10258459457377,p10258459511623,True.intro⟩ (by decide +kernel)

theorem span3202883 {m : ℕ} (lo : 3202883 ≤ m) (hi : m < 3202891) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202883
  · simpa only [same] using at3202883
  · exact False.elim (no_prime_in_gap (start:=3202884) (ds:=[2,5,2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private def table3202891 : List Entry := [⟨2,8,5,10258510757837⟩,⟨3,11,6,10258510757731⟩,⟨11,9,2,10258510757857⟩,⟨27,2,9,10258510756751⟩,⟨2,16,7,10258510756727⟩,⟨3,3,8,10258510757441⟩,⟨11,15,10,10258510754257⟩,⟨27,13,12,10258510736939⟩]
private theorem at3202891 : Packed 3202891 :=
  packed_of_table table3202891 (by decide +kernel) ⟨p10258510757837,p10258510757731,p10258510757857,p10258510756751,p10258510756727,p10258510757441,p10258510754257,p10258510736939,True.intro⟩ (by decide +kernel)

theorem span3202891 {m : ℕ} (lo : 3202891 ≤ m) (hi : m < 3202921) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202891
  · simpa only [same] using at3202891
  · exact False.elim (no_prime_in_gap (start:=3202892) (ds:=[2,3,2,5,2,79,2,3,2,13,2,11,2,3,2,563,2,47,2,3,2,7,2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3202921 : List Entry := [⟨2,8,7,10258702932053⟩,⟨3,6,5,10258702932211⟩,⟨11,10,3,10258702932193⟩,⟨27,15,2,10258702931657⟩,⟨2,2,10,10258702929217⟩,⟨3,7,6,10258702932167⟩,⟨11,3,8,10258702931809⟩,⟨27,13,12,10258702911299⟩]
private theorem at3202921 : Packed 3202921 :=
  packed_of_table table3202921 (by decide +kernel) ⟨p10258702932053,p10258702932211,p10258702932193,p10258702931657,p10258702929217,p10258702932167,p10258702931809,p10258702911299,True.intro⟩ (by decide +kernel)

theorem span3202921 {m : ℕ} (lo : 3202921 ≤ m) (hi : m < 3202937) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202921
  · simpa only [same] using at3202921
  · exact False.elim (no_prime_in_gap (start:=3202922) (ds:=[2,3,2,5,2,7,2,3,2,307,2,59,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202937 : List Entry := [⟨2,4,5,10258805425943⟩,⟨3,5,6,10258805425903⟩,⟨11,9,7,10258805425777⟩,⟨27,12,8,10258805425411⟩,⟨2,16,10,10258805421959⟩,⟨3,11,3,10258805425879⟩,⟨11,14,12,10258805404867⟩,⟨27,18,2,10258805423411⟩]
private theorem at3202937 : Packed 3202937 :=
  packed_of_table table3202937 (by decide +kernel) ⟨p10258805425943,p10258805425903,p10258805425777,p10258805425411,p10258805421959,p10258805425879,p10258805404867,p10258805423411,True.intro⟩ (by decide +kernel)

theorem span3202937 {m : ℕ} (lo : 3202937 ≤ m) (hi : m < 3202939) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202937
  · simpa only [same] using at3202937
  · exact False.elim (no_prime_in_gap (start:=3202938) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3202939 : List Entry := [⟨2,10,4,10258818237659⟩,⟨3,12,8,10258818237139⟩,⟨11,18,2,10258818235147⟩,⟨27,7,6,10258818237671⟩,⟨2,8,7,10258818237533⟩,⟨3,17,3,10258818236123⟩,⟨11,24,11,10258818183443⟩,⟨27,21,10,10258818223777⟩]
private theorem at3202939 : Packed 3202939 :=
  packed_of_table table3202939 (by decide +kernel) ⟨p10258818237659,p10258818237139,p10258818235147,p10258818237671,p10258818237533,p10258818236123,p10258818183443,p10258818223777,True.intro⟩ (by decide +kernel)

theorem span3202939 {m : ℕ} (lo : 3202939 ≤ m) (hi : m < 3202943) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202939
  · simpa only [same] using at3202939
  · exact False.elim (no_prime_in_gap (start:=3202940) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202943 : List Entry := [⟨2,4,5,10258843861223⟩,⟨3,10,3,10258843861193⟩,⟨11,3,8,10258843860817⟩,⟨27,5,6,10258843861207⟩,⟨2,2,13,10258843806961⟩,⟨3,17,9,10258843858499⟩,⟨11,15,7,10258843860481⟩,⟨27,18,2,10258843858691⟩]
private theorem at3202943 : Packed 3202943 :=
  packed_of_table table3202943 (by decide +kernel) ⟨p10258843861223,p10258843861193,p10258843860817,p10258843861207,p10258843806961,p10258843858499,p10258843860481,p10258843858691,True.intro⟩ (by decide +kernel)

theorem span3202943 {m : ℕ} (lo : 3202943 ≤ m) (hi : m < 3202967) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202943
  · simpa only [same] using at3202943
  · exact False.elim (no_prime_in_gap (start:=3202944) (ds:=[2,5,2,3,2,53,2,31,2,3,2,5,2,23,2,3,2,41,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3202967 : List Entry := [⟨2,10,5,10258997603011⟩,⟨3,11,9,10258997601847⟩,⟨11,4,6,10258997603033⟩,⟨27,13,3,10258997602879⟩,⟨2,17,8,10258997601053⟩,⟨3,18,7,10258997600339⟩,⟨11,22,12,10258997564653⟩,⟨27,6,10,10258997600083⟩]
private theorem at3202967 : Packed 3202967 :=
  packed_of_table table3202967 (by decide +kernel) ⟨p10258997603011,p10258997601847,p10258997603033,p10258997602879,p10258997601053,p10258997600339,p10258997564653,p10258997600083,True.intro⟩ (by decide +kernel)

theorem span3202967 {m : ℕ} (lo : 3202967 ≤ m) (hi : m < 3202993) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202967
  · simpa only [same] using at3202967
  · exact False.elim (no_prime_in_gap (start:=3202968) (ds:=[2,7,2,3,2,1129,2,5,2,3,2,13,2,1657,2,3,2,5,2,17,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3202993 : List Entry := [⟨2,5,4,10259164158037⟩,⟨3,9,2,10259164158017⟩,⟨11,2,12,10259164137323⟩,⟨27,14,9,10259164156543⟩,⟨2,10,5,10259164157971⟩,⟨3,18,7,10259164155299⟩,⟨11,23,6,10259164129339⟩,⟨27,3,10,10259164155049⟩]
private theorem at3202993 : Packed 3202993 :=
  packed_of_table table3202993 (by decide +kernel) ⟨p10259164158037,p10259164158017,p10259164137323,p10259164156543,p10259164157971,p10259164155299,p10259164129339,p10259164155049,True.intro⟩ (by decide +kernel)

theorem span3202993 {m : ℕ} (lo : 3202993 ≤ m) (hi : m < 3203009) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3202993
  · simpa only [same] using at3202993
  · exact False.elim (no_prime_in_gap (start:=3202994) (ds:=[2,3,2,7,2,487,2,3,2,23,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
