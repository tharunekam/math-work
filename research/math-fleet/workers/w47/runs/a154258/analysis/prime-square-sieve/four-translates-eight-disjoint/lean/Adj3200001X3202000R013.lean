import AdjacentEightKernel
import Adj3200001X3202000P041

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3202000

private def table3201817 : List Entry := [⟨2,7,8,10251632101037⟩,⟨3,17,9,10251632098739⟩,⟨11,16,6,10251632100449⟩,⟨27,18,10,10251632095907⟩,⟨2,20,5,10251632094701⟩,⟨3,21,4,10251632090537⟩,⟨11,23,12,10251632052107⟩,⟨27,6,13,10251632047219⟩]
private theorem at3201817 : Packed 3201817 :=
  packed_of_table table3201817 (by decide +kernel) ⟨p10251632101037,p10251632098739,p10251632100449,p10251632095907,p10251632094701,p10251632090537,p10251632052107,p10251632047219,True.intro⟩ (by decide +kernel)

theorem span3201817 {m : ℕ} (lo : 3201817 ≤ m) (hi : m < 3201833) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201817
  · simpa only [same] using at3201817
  · exact False.elim (no_prime_in_gap (start:=3201818) (ds:=[2,3,2,7,2,19,2,3,2,137,2,61,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201833 : List Entry := [⟨2,10,7,10251734559667⟩,⟨3,3,8,10251734559449⟩,⟨11,15,4,10251734559281⟩,⟨27,18,11,10251734549411⟩,⟨2,16,2,10251734558903⟩,⟨3,13,9,10251734558503⟩,⟨11,17,6,10251734558239⟩,⟨27,22,3,10251734542201⟩]
private theorem at3201833 : Packed 3201833 :=
  packed_of_table table3201833 (by decide +kernel) ⟨p10251734559667,p10251734559449,p10251734559281,p10251734549411,p10251734558903,p10251734558503,p10251734558239,p10251734542201,True.intro⟩ (by decide +kernel)

theorem span3201833 {m : ℕ} (lo : 3201833 ≤ m) (hi : m < 3201839) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201833
  · simpa only [same] using at3201833
  · exact False.elim (no_prime_in_gap (start:=3201834) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201839 : List Entry := [⟨2,14,4,10251772981537⟩,⟨3,18,2,10251772979339⟩,⟨11,15,5,10251772981297⟩,⟨27,12,8,10251772981363⟩,⟨2,2,10,10251772978897⟩,⟨3,3,14,10251772839793⟩,⟨11,4,9,10251772980773⟩,⟨27,17,6,10251772980287⟩]
private theorem at3201839 : Packed 3201839 :=
  packed_of_table table3201839 (by decide +kernel) ⟨p10251772981537,p10251772979339,p10251772981297,p10251772981363,p10251772978897,p10251772839793,p10251772980773,p10251772980287,True.intro⟩ (by decide +kernel)

theorem span3201839 {m : ℕ} (lo : 3201839 ≤ m) (hi : m < 3201851) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201839
  · simpa only [same] using at3201839
  · exact False.elim (no_prime_in_gap (start:=3201840) (ds:=[2,197,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201851 : List Entry := [⟨2,10,5,10251849826123⟩,⟨3,6,7,10251849826027⟩,⟨11,15,4,10251849825593⟩,⟨27,13,3,10251849825991⟩,⟨2,2,10,10251849823177⟩,⟨3,3,11,10251849818281⟩,⟨11,17,6,10251849824551⟩,⟨27,5,9,10251849825067⟩]
private theorem at3201851 : Packed 3201851 :=
  packed_of_table table3201851 (by decide +kernel) ⟨p10251849826123,p10251849826027,p10251849825593,p10251849825991,p10251849823177,p10251849818281,p10251849824551,p10251849825067,True.intro⟩ (by decide +kernel)

theorem span3201851 {m : ℕ} (lo : 3201851 ≤ m) (hi : m < 3201857) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201851
  · simpa only [same] using at3201851
  · exact False.elim (no_prime_in_gap (start:=3201852) (ds:=[2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201857 : List Entry := [⟨2,16,2,10251888247463⟩,⟨3,2,3,10251888248447⟩,⟨11,18,10,10251888242851⟩,⟨27,6,5,10251888248443⟩,⟨2,4,13,10251888194159⟩,⟨3,11,6,10251888248299⟩,⟨11,13,12,10251888227491⟩,⟨27,3,11,10251888240553⟩]
private theorem at3201857 : Packed 3201857 :=
  packed_of_table table3201857 (by decide +kernel) ⟨p10251888247463,p10251888248447,p10251888242851,p10251888248443,p10251888194159,p10251888248299,p10251888227491,p10251888240553,True.intro⟩ (by decide +kernel)

theorem span3201857 {m : ℕ} (lo : 3201857 ≤ m) (hi : m < 3201893) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201857
  · simpa only [same] using at3201857
  · exact False.elim (no_prime_in_gap (start:=3201858) (ds:=[2,389,2,3,2,7,2,5,2,3,2,11,2,59,2,3,2,5,2,7,2,3,2,1153,2,239,2,3,2,13,2,53,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201893 : List Entry := [⟨2,17,8,10252118781413⟩,⟨3,6,5,10252118783419⟩,⟨11,15,7,10252118782681⟩,⟨27,2,9,10252118782319⟩,⟨2,4,11,10252118775527⟩,⟨3,19,3,10252118779267⟩,⟨11,13,12,10252118762491⟩,⟨27,9,10,10252118780417⟩]
private theorem at3201893 : Packed 3201893 :=
  packed_of_table table3201893 (by decide +kernel) ⟨p10252118781413,p10252118783419,p10252118782681,p10252118782319,p10252118775527,p10252118779267,p10252118762491,p10252118780417,True.intro⟩ (by decide +kernel)

theorem span3201893 {m : ℕ} (lo : 3201893 ≤ m) (hi : m < 3201901) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201893
  · simpa only [same] using at3201893
  · exact False.elim (no_prime_in_gap (start:=3201894) (ds:=[2,5,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3201901 : List Entry := [⟨2,2,7,10252170013633⟩,⟨3,11,3,10252170013711⟩,⟨11,9,5,10252170013753⟩,⟨27,14,6,10252170013387⟩,⟨2,10,11,10252170005827⟩,⟨3,17,9,10252170011051⟩,⟨11,18,2,10252170011227⟩,⟨27,12,8,10252170013243⟩]
private theorem at3201901 : Packed 3201901 :=
  packed_of_table table3201901 (by decide +kernel) ⟨p10252170013633,p10252170013711,p10252170013753,p10252170013387,p10252170005827,p10252170011051,p10252170011227,p10252170013243,True.intro⟩ (by decide +kernel)

theorem span3201901 {m : ℕ} (lo : 3201901 ≤ m) (hi : m < 3201911) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201901
  · simpa only [same] using at3201901
  · exact False.elim (no_prime_in_gap (start:=3201902) (ds:=[2,3,2,5,2,269,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201911 : List Entry := [⟨2,10,2,10252234051867⟩,⟨3,17,9,10252234049171⟩,⟨11,9,8,10252234051457⟩,⟨27,19,3,10252234047763⟩,⟨2,4,13,10252233997631⟩,⟨3,21,11,10252234033057⟩,⟨11,11,12,10252234031107⟩,⟨27,18,10,10252234046339⟩]
private theorem at3201911 : Packed 3201911 :=
  packed_of_table table3201911 (by decide +kernel) ⟨p10252234051867,p10252234049171,p10252234051457,p10252234047763,p10252233997631,p10252234033057,p10252234031107,p10252234046339,True.intro⟩ (by decide +kernel)

theorem span3201911 {m : ℕ} (lo : 3201911 ≤ m) (hi : m < 3201917) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201911
  · simpa only [same] using at3201911
  · exact False.elim (no_prime_in_gap (start:=3201912) (ds:=[2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201917 : List Entry := [⟨2,10,5,10252272474811⟩,⟨3,3,8,10252272474449⟩,⟨11,4,6,10252272474833⟩,⟨27,19,3,10252272470731⟩,⟨2,7,11,10252272466957⟩,⟨3,5,9,10252272473731⟩,⟨11,18,10,10252272469291⟩,⟨27,30,14,10252271500747⟩]
private theorem at3201917 : Packed 3201917 :=
  packed_of_table table3201917 (by decide +kernel) ⟨p10252272474811,p10252272474449,p10252272474833,p10252272470731,p10252272466957,p10252272473731,p10252272469291,p10252271500747,True.intro⟩ (by decide +kernel)

theorem span3201917 {m : ℕ} (lo : 3201917 ≤ m) (hi : m < 3201923) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201917
  · simpa only [same] using at3201917
  · exact False.elim (no_prime_in_gap (start:=3201918) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201923 : List Entry := [⟨2,7,4,10252310897909⟩,⟨3,11,3,10252310897839⟩,⟨11,18,10,10252310892331⟩,⟨27,2,9,10252310896799⟩,⟨2,10,7,10252310897707⟩,⟨3,6,8,10252310897483⟩,⟨11,15,11,10252310889409⟩,⟨27,19,6,10252310893711⟩]
private theorem at3201923 : Packed 3201923 :=
  packed_of_table table3201923 (by decide +kernel) ⟨p10252310897909,p10252310897839,p10252310892331,p10252310896799,p10252310897707,p10252310897483,p10252310889409,p10252310893711,True.intro⟩ (by decide +kernel)

theorem span3201923 {m : ℕ} (lo : 3201923 ≤ m) (hi : m < 3201929) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201923
  · simpa only [same] using at3201923
  · exact False.elim (no_prime_in_gap (start:=3201924) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3202000
