import AdjacentEightKernel
import Adj3200001X3220000P227
import Adj3200001X3220000P228

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3203807 : List Entry := [⟨2,4,2,10264379293247⟩,⟨3,9,5,10264379293193⟩,⟨11,17,6,10264379291599⟩,⟨27,13,3,10264379293039⟩,⟨2,7,10,10264379290213⟩,⟨3,15,7,10264379292473⟩,⟨11,18,4,10264379290667⟩,⟨27,11,9,10264379292031⟩]
private theorem at3203807 : Packed 3203807 :=
  packed_of_table table3203807 (by decide +kernel) ⟨p10264379293247,p10264379293193,p10264379291599,p10264379293039,p10264379290213,p10264379292473,p10264379290667,p10264379292031,True.intro⟩ (by decide +kernel)

theorem span3203807 {m : ℕ} (lo : 3203807 ≤ m) (hi : m < 3203857) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203807
  · simpa only [same] using at3203807
  · exact False.elim (no_prime_in_gap (start:=3203808) (ds:=[2,7,2,3,2,97,2,5,2,3,2,31,2,101,2,3,2,5,2,11,2,3,2,23,2,29,2,3,2,7,2,1553,2,3,2,283,2,5,2,3,2,11,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3203857 : List Entry := [⟨2,2,11,10264699668529⟩,⟨3,11,3,10264699676359⟩,⟨11,10,9,10264699675249⟩,⟨27,6,5,10264699676443⟩,⟨2,5,16,10264698702277⟩,⟨3,18,7,10264699673699⟩,⟨11,17,12,10264699654127⟩,⟨27,15,10,10264699672841⟩]
private theorem at3203857 : Packed 3203857 :=
  packed_of_table table3203857 (by decide +kernel) ⟨p10264699668529,p10264699676359,p10264699675249,p10264699676443,p10264698702277,p10264699673699,p10264699654127,p10264699672841,True.intro⟩ (by decide +kernel)

theorem span3203857 {m : ℕ} (lo : 3203857 ≤ m) (hi : m < 3203861) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203857
  · simpa only [same] using at3203857
  · exact False.elim (no_prime_in_gap (start:=3203858) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203861 : List Entry := [⟨2,2,5,10264725307297⟩,⟨3,6,4,10264725307307⟩,⟨11,3,8,10264725306889⟩,⟨27,14,3,10264725306967⟩,⟨2,10,11,10264725299347⟩,⟨3,13,6,10264725307027⟩,⟨11,15,2,10264725306721⟩,⟨27,7,9,10264725306179⟩]
private theorem at3203861 : Packed 3203861 :=
  packed_of_table table3203861 (by decide +kernel) ⟨p10264725307297,p10264725307307,p10264725306889,p10264725306967,p10264725299347,p10264725307027,p10264725306721,p10264725306179,True.intro⟩ (by decide +kernel)

theorem span3203861 {m : ℕ} (lo : 3203861 ≤ m) (hi : m < 3203869) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203861
  · simpa only [same] using at3203861
  · exact False.elim (no_prime_in_gap (start:=3203862) (ds:=[2,13,2,3,2,37,2]) (by decide +kernel) (by omega) hi prime)

private def table3203869 : List Entry := [⟨2,13,8,10264776568489⟩,⟨3,9,11,10264776561209⟩,⟨11,10,6,10264776569053⟩,⟨27,17,3,10264776567587⟩,⟨2,8,10,10264776566117⟩,⟨3,22,9,10264776550297⟩,⟨11,18,2,10264776566587⟩,⟨27,30,5,10264775737123⟩]
private theorem at3203869 : Packed 3203869 :=
  packed_of_table table3203869 (by decide +kernel) ⟨p10264776568489,p10264776561209,p10264776569053,p10264776567587,p10264776566117,p10264776550297,p10264776566587,p10264775737123,True.intro⟩ (by decide +kernel)

theorem span3203869 {m : ℕ} (lo : 3203869 ≤ m) (hi : m < 3203909) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203869
  · simpa only [same] using at3203869
  · exact False.elim (no_prime_in_gap (start:=3203870) (ds:=[2,3,2,67,2,5,2,3,2,7,2,31,2,3,2,5,2,43,2,3,2,29,2,7,2,3,2,73,2,157,2,3,2,53,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203909 : List Entry := [⟨2,4,2,10265032880279⟩,⟨3,6,5,10265032880251⟩,⟨11,9,8,10265032879817⟩,⟨27,10,9,10265032879097⟩,⟨2,19,4,10265032876093⟩,⟨3,18,7,10265032877531⟩,⟨11,12,10,10265032877123⟩,⟨27,17,6,10265032878647⟩]
private theorem at3203909 : Packed 3203909 :=
  packed_of_table table3203909 (by decide +kernel) ⟨p10265032880279,p10265032880251,p10265032879817,p10265032879097,p10265032876093,p10265032877531,p10265032877123,p10265032878647,True.intro⟩ (by decide +kernel)

theorem span3203909 {m : ℕ} (lo : 3203909 ≤ m) (hi : m < 3203917) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203909
  · simpa only [same] using at3203909
  · exact False.elim (no_prime_in_gap (start:=3203910) (ds:=[2,89,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3203917 : List Entry := [⟨2,5,4,10265084142877⟩,⟨3,9,7,10265084142689⟩,⟨11,16,3,10265084141909⟩,⟨27,15,5,10265084142281⟩,⟨2,7,8,10265084142437⟩,⟨3,14,6,10265084142451⟩,⟨11,17,9,10265084140147⟩,⟨27,18,10,10265084137307⟩]
private theorem at3203917 : Packed 3203917 :=
  packed_of_table table3203917 (by decide +kernel) ⟨p10265084142877,p10265084142689,p10265084141909,p10265084142281,p10265084142437,p10265084142451,p10265084140147,p10265084137307,True.intro⟩ (by decide +kernel)

theorem span3203917 {m : ℕ} (lo : 3203917 ≤ m) (hi : m < 3203927) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203917
  · simpa only [same] using at3203917
  · exact False.elim (no_prime_in_gap (start:=3203918) (ds:=[2,3,2,7,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203927 : List Entry := [⟨2,7,7,10265148221149⟩,⟨3,11,3,10265148221239⟩,⟨11,23,12,10265148171947⟩,⟨27,6,8,10265148220907⟩,⟨2,16,2,10265148220343⟩,⟨3,17,6,10265148219671⟩,⟨11,24,11,10265148167051⟩,⟨27,19,9,10265148216019⟩]
private theorem at3203927 : Packed 3203927 :=
  packed_of_table table3203927 (by decide +kernel) ⟨p10265148221149,p10265148221239,p10265148171947,p10265148220907,p10265148220343,p10265148219671,p10265148167051,p10265148216019,True.intro⟩ (by decide +kernel)

theorem span3203927 {m : ℕ} (lo : 3203927 ≤ m) (hi : m < 3203929) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203927
  · simpa only [same] using at3203927
  · exact False.elim (no_prime_in_gap (start:=3203928) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3203929 : List Entry := [⟨2,10,4,10265161036979⟩,⟨3,7,6,10265161036967⟩,⟨11,15,2,10265161036441⟩,⟨27,13,3,10265161036831⟩,⟨2,17,5,10265161035421⟩,⟨3,21,7,10265161025929⟩,⟨11,20,9,10265161029131⟩,⟨27,3,10,10265161034041⟩]
private theorem at3203929 : Packed 3203929 :=
  packed_of_table table3203929 (by decide +kernel) ⟨p10265161036979,p10265161036967,p10265161036441,p10265161036831,p10265161035421,p10265161025929,p10265161029131,p10265161034041,True.intro⟩ (by decide +kernel)

theorem span3203929 {m : ℕ} (lo : 3203929 ≤ m) (hi : m < 3203933) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203929
  · simpa only [same] using at3203929
  · exact False.elim (no_prime_in_gap (start:=3203930) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203933 : List Entry := [⟨2,7,7,10265186668309⟩,⟨3,6,8,10265186668043⟩,⟨11,15,2,10265186667889⟩,⟨27,22,3,10265186650801⟩,⟨2,8,11,10265186660549⟩,⟨3,18,5,10265186665883⟩,⟨11,10,9,10265186667289⟩,⟨27,11,12,10265186647691⟩]
private theorem at3203933 : Packed 3203933 :=
  packed_of_table table3203933 (by decide +kernel) ⟨p10265186668309,p10265186668043,p10265186667889,p10265186650801,p10265186660549,p10265186665883,p10265186667289,p10265186647691,True.intro⟩ (by decide +kernel)

theorem span3203933 {m : ℕ} (lo : 3203933 ≤ m) (hi : m < 3203957) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203933
  · simpa only [same] using at3203933
  · exact False.elim (no_prime_in_gap (start:=3203934) (ds:=[2,5,2,3,2,17,2,13,2,3,2,5,2,149,2,3,2,19,2,683,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3203957 : List Entry := [⟨2,4,2,10265340457847⟩,⟨3,6,5,10265340457819⟩,⟨11,13,12,10265340436891⟩,⟨27,2,6,10265340457811⟩,⟨2,7,4,10265340457829⟩,⟨3,10,3,10265340457793⟩,⟨11,24,14,10265340269363⟩,⟨27,3,11,10265340449953⟩]
private theorem at3203957 : Packed 3203957 :=
  packed_of_table table3203957 (by decide +kernel) ⟨p10265340457847,p10265340457819,p10265340436891,p10265340457811,p10265340457829,p10265340457793,p10265340269363,p10265340449953,True.intro⟩ (by decide +kernel)

theorem span3203957 {m : ℕ} (lo : 3203957 ≤ m) (hi : m < 3203999) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3203957
  · simpa only [same] using at3203957
  · exact False.elim (no_prime_in_gap (start:=3203958) (ds:=[2,11,2,3,2,7,2,5,2,3,2,23,2,709,2,3,2,5,2,7,2,3,2,11,2,233,2,3,2,911,2,19,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
