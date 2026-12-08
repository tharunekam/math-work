import AdjacentEightKernel
import Adj3200001X3220000P233
import Adj3200001X3220000P234

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3204983 : List Entry := [⟨2,4,2,10271916030287⟩,⟨3,5,3,10271916030283⟩,⟨11,15,7,10271916029521⟩,⟨27,2,9,10271916029159⟩,⟨2,7,4,10271916030269⟩,⟨3,17,6,10271916028631⟩,⟨11,18,5,10271916027691⟩,⟨27,6,10,10271916027283⟩]
private theorem at3204983 : Packed 3204983 :=
  packed_of_table table3204983 (by decide +kernel) ⟨p10271916030287,p10271916030283,p10271916029521,p10271916029159,p10271916030269,p10271916028631,p10271916027691,p10271916027283,True.intro⟩ (by decide +kernel)

theorem span3204983 {m : ℕ} (lo : 3204983 ≤ m) (hi : m < 3204991) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204983
  · simpa only [same] using at3204983
  · exact False.elim (no_prime_in_gap (start:=3204984) (ds:=[2,5,2,3,2,479,2]) (by decide +kernel) (by omega) hi prime)

private def table3204991 : List Entry := [⟨2,2,7,10271967309913⟩,⟨3,6,4,10271967310067⟩,⟨11,9,10,10271967307033⟩,⟨27,13,9,10271967308719⟩,⟨2,11,8,10271967309553⟩,⟨3,15,5,10271967309449⟩,⟨11,12,11,10271967302027⟩,⟨27,19,3,10271967305923⟩]
private theorem at3204991 : Packed 3204991 :=
  packed_of_table table3204991 (by decide +kernel) ⟨p10271967309913,p10271967310067,p10271967307033,p10271967308719,p10271967309553,p10271967309449,p10271967302027,p10271967305923,True.intro⟩ (by decide +kernel)

theorem span3204991 {m : ℕ} (lo : 3204991 ≤ m) (hi : m < 3205003) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204991
  · simpa only [same] using at3204991
  · exact False.elim (no_prime_in_gap (start:=3204992) (ds:=[2,3,2,5,2,31,2,3,2,61,2]) (by decide +kernel) (by omega) hi prime)

private def table3205003 : List Entry := [⟨2,4,5,10272044229983⟩,⟨3,7,9,10272044228843⟩,⟨11,16,6,10272044228969⟩,⟨27,27,2,10272044033617⟩,⟨2,14,8,10272044229193⟩,⟨3,9,14,10272044087849⟩,⟨11,18,10,10272044224411⟩,⟨27,5,15,10272043857931⟩]
private theorem at3205003 : Packed 3205003 :=
  packed_of_table table3205003 (by decide +kernel) ⟨p10272044229983,p10272044228843,p10272044228969,p10272044033617,p10272044229193,p10272044087849,p10272044224411,p10272043857931,True.intro⟩ (by decide +kernel)

theorem span3205003 {m : ℕ} (lo : 3205003 ≤ m) (hi : m < 3205009) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205003
  · simpa only [same] using at3205003
  · exact False.elim (no_prime_in_gap (start:=3205004) (ds:=[2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3205009 : List Entry := [⟨2,5,8,10272082689637⟩,⟨3,6,7,10272082689907⟩,⟨11,12,5,10272082689923⟩,⟨27,14,3,10272082689727⟩,⟨2,23,10,10272082658401⟩,⟨3,2,9,10272082688927⟩,⟨11,18,11,10272082679587⟩,⟨27,19,6,10272082685863⟩]
private theorem at3205009 : Packed 3205009 :=
  packed_of_table table3205009 (by decide +kernel) ⟨p10272082689637,p10272082689907,p10272082689923,p10272082689727,p10272082658401,p10272082688927,p10272082679587,p10272082685863,True.intro⟩ (by decide +kernel)

theorem span3205009 {m : ℕ} (lo : 3205009 ≤ m) (hi : m < 3205039) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205009
  · simpa only [same] using at3205009
  · exact False.elim (no_prime_in_gap (start:=3205010) (ds:=[2,3,2,7,2,5,2,3,2,113,2,467,2,3,2,5,2,7,2,3,2,1613,2,13,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3205039 : List Entry := [⟨2,7,4,10272274991501⟩,⟨3,6,5,10272274991491⟩,⟨11,12,7,10272274991219⟩,⟨27,5,9,10272274990387⟩,⟨2,10,2,10272274991467⟩,⟨3,11,6,10272274991371⟩,⟨11,3,8,10272274991089⟩,⟨27,17,3,10272274989947⟩]
private theorem at3205039 : Packed 3205039 :=
  packed_of_table table3205039 (by decide +kernel) ⟨p10272274991501,p10272274991491,p10272274991219,p10272274990387,p10272274991467,p10272274991371,p10272274991089,p10272274989947,True.intro⟩ (by decide +kernel)

theorem span3205039 {m : ℕ} (lo : 3205039 ≤ m) (hi : m < 3205049) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205039
  · simpa only [same] using at3205039
  · exact False.elim (no_prime_in_gap (start:=3205040) (ds:=[2,3,2,739,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205049 : List Entry := [⟨2,4,7,10272339092231⟩,⟨3,10,9,10272339091193⟩,⟨11,3,8,10272339091969⟩,⟨27,14,3,10272339092047⟩,⟨2,20,2,10272339085637⟩,⟨3,17,6,10272339090743⟩,⟨11,18,4,10272339089819⟩,⟨27,15,10,10272339088793⟩]
private theorem at3205049 : Packed 3205049 :=
  packed_of_table table3205049 (by decide +kernel) ⟨p10272339092231,p10272339091193,p10272339091969,p10272339092047,p10272339085637,p10272339090743,p10272339089819,p10272339088793,True.intro⟩ (by decide +kernel)

theorem span3205049 {m : ℕ} (lo : 3205049 ≤ m) (hi : m < 3205063) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205049
  · simpa only [same] using at3205049
  · exact False.elim (no_prime_in_gap (start:=3205050) (ds:=[2,29,2,3,2,5,2,59,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3205063 : List Entry := [⟨2,10,7,10272428833747⟩,⟨3,6,5,10272428833939⟩,⟨11,4,6,10272428833913⟩,⟨27,3,8,10272428833553⟩,⟨2,13,4,10272428833729⟩,⟨3,21,10,10272428820001⟩,⟨11,15,2,10272428833369⟩,⟨27,19,9,10272428828659⟩]
private theorem at3205063 : Packed 3205063 :=
  packed_of_table table3205063 (by decide +kernel) ⟨p10272428833747,p10272428833939,p10272428833913,p10272428833553,p10272428833729,p10272428820001,p10272428833369,p10272428828659,True.intro⟩ (by decide +kernel)

theorem span3205063 {m : ℕ} (lo : 3205063 ≤ m) (hi : m < 3205087) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205063
  · simpa only [same] using at3205063
  · exact False.elim (no_prime_in_gap (start:=3205064) (ds:=[2,3,2,1237,2,7,2,3,2,23,2,5,2,3,2,67,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3205087 : List Entry := [⟨2,4,5,10272582677543⟩,⟨3,11,9,10272582676327⟩,⟨11,20,3,10272582670811⟩,⟨27,5,6,10272582677527⟩,⟨2,13,8,10272582676897⟩,⟨3,21,10,10272582663601⟩,⟨11,24,2,10272582631211⟩,⟨27,9,7,10272582677393⟩]
private theorem at3205087 : Packed 3205087 :=
  packed_of_table table3205087 (by decide +kernel) ⟨p10272582677543,p10272582676327,p10272582670811,p10272582677527,p10272582676897,p10272582663601,p10272582631211,p10272582677393,True.intro⟩ (by decide +kernel)

theorem span3205087 {m : ℕ} (lo : 3205087 ≤ m) (hi : m < 3205141) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205087
  · simpa only [same] using at3205087
  · exact False.elim (no_prime_in_gap (start:=3205088) (ds:=[2,3,2,19,2,41,2,3,2,7,2,127,2,3,2,11,2,5,2,3,2,29,2,7,2,3,2,5,2,271,2,3,2,31,2,61,2,3,2,293,2,17,2,3,2,601,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3205141 : List Entry := [⟨2,10,4,10272928829819⟩,⟨3,6,7,10272928829707⟩,⟨11,9,5,10272928829833⟩,⟨27,13,3,10272928829671⟩,⟨2,2,8,10272928829441⟩,⟨3,18,11,10272928819379⟩,⟨11,4,9,10272928828733⟩,⟨27,21,2,10272928818961⟩]
private theorem at3205141 : Packed 3205141 :=
  packed_of_table table3205141 (by decide +kernel) ⟨p10272928829819,p10272928829707,p10272928829833,p10272928829671,p10272928829441,p10272928819379,p10272928828733,p10272928818961,True.intro⟩ (by decide +kernel)

theorem span3205141 {m : ℕ} (lo : 3205141 ≤ m) (hi : m < 3205217) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205141
  · simpa only [same] using at3205141
  · exact False.elim (no_prime_in_gap (start:=3205142) (ds:=[2,3,2,5,2,11,2,3,2,193,2,7,2,3,2,89,2,563,2,3,2,13,2,5,2,3,2,11,2,97,2,3,2,5,2,43,2,3,2,7,2,31,2,3,2,317,2,13,2,3,2,401,2,5,2,3,2,37,2,139,2,3,2,5,2,337,2,3,2,23,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205217 : List Entry := [⟨2,10,7,10273416016867⟩,⟨3,9,2,10273416017057⟩,⟨11,7,6,10273416017023⟩,⟨27,13,3,10273416016879⟩,⟨2,17,10,10273416012469⟩,⟨3,5,9,10273416015931⟩,⟨11,15,4,10273416016481⟩,⟨27,3,8,10273416016673⟩]
private theorem at3205217 : Packed 3205217 :=
  packed_of_table table3205217 (by decide +kernel) ⟨p10273416016867,p10273416017057,p10273416017023,p10273416016879,p10273416012469,p10273416015931,p10273416016481,p10273416016673,True.intro⟩ (by decide +kernel)

theorem span3205217 {m : ℕ} (lo : 3205217 ≤ m) (hi : m < 3205219) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205217
  · simpa only [same] using at3205217
  · exact False.elim (no_prime_in_gap (start:=3205218) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
