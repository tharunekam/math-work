import AdjacentEightKernel
import Adj3200001X3220000P294
import Adj3200001X3220000P295

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3215809 : List Entry := [⟨2,2,4,10341427524473⟩,⟨3,11,6,10341427524331⟩,⟨11,12,2,10341427524347⟩,⟨27,15,5,10341427523873⟩,⟨2,7,7,10341427524301⟩,⟨3,9,11,10341427516529⟩,⟨11,10,9,10341427523281⟩,⟨27,4,12,10341427503769⟩]
private theorem at3215809 : Packed 3215809 :=
  packed_of_table table3215809 (by decide +kernel) ⟨p10341427524473,p10341427524331,p10341427524347,p10341427523873,p10341427524301,p10341427516529,p10341427523281,p10341427503769,True.intro⟩ (by decide +kernel)

theorem span3215809 {m : ℕ} (lo : 3215809 ≤ m) (hi : m < 3215819) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215809
  · simpa only [same] using at3215809
  · exact False.elim (no_prime_in_gap (start:=3215810) (ds:=[2,3,2,547,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215819 : List Entry := [⟨2,4,7,10341491840591⟩,⟨3,13,6,10341491840467⟩,⟨11,9,2,10341491840737⟩,⟨27,15,5,10341491840153⟩,⟨2,17,4,10341491839157⟩,⟨3,12,8,10341491840179⟩,⟨11,18,10,10341491835163⟩,⟨27,8,12,10341491820031⟩]
private theorem at3215819 : Packed 3215819 :=
  packed_of_table table3215819 (by decide +kernel) ⟨p10341491840591,p10341491840467,p10341491840737,p10341491840153,p10341491839157,p10341491840179,p10341491835163,p10341491820031,True.intro⟩ (by decide +kernel)

theorem span3215819 {m : ℕ} (lo : 3215819 ≤ m) (hi : m < 3215833) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215819
  · simpa only [same] using at3215819
  · exact False.elim (no_prime_in_gap (start:=3215820) (ds:=[2,7,2,3,2,5,2,109,2,3,2,157,2]) (by decide +kernel) (by omega) hi prime)

private def table3215833 : List Entry := [⟨2,5,4,10341581883877⟩,⟨3,9,5,10341581883833⟩,⟨11,4,9,10341581882741⟩,⟨27,21,2,10341581872969⟩,⟨2,11,8,10341581883361⟩,⟨3,18,10,10341581878283⟩,⟨11,2,12,10341581863163⟩,⟨27,22,3,10341581866201⟩]
private theorem at3215833 : Packed 3215833 :=
  packed_of_table table3215833 (by decide +kernel) ⟨p10341581883877,p10341581883833,p10341581882741,p10341581872969,p10341581883361,p10341581878283,p10341581863163,p10341581866201,True.intro⟩ (by decide +kernel)

theorem span3215833 {m : ℕ} (lo : 3215833 ≤ m) (hi : m < 3215879) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215833
  · simpa only [same] using at3215833
  · exact False.elim (no_prime_in_gap (start:=3215834) (ds:=[2,3,2,23,2,11,2,3,2,1117,2,5,2,3,2,7,2,211,2,3,2,5,2,821,2,3,2,11,2,7,2,3,2,113,2,73,2,3,2,17,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215879 : List Entry := [⟨2,2,4,10341877742633⟩,⟨3,6,5,10341877742611⟩,⟨11,12,2,10341877742507⟩,⟨27,21,8,10341877731281⟩,⟨2,16,10,10341877738631⟩,⟨3,19,9,10341877737307⟩,⟨11,15,7,10341877741873⟩,⟨27,25,6,10341877667579⟩]
private theorem at3215879 : Packed 3215879 :=
  packed_of_table table3215879 (by decide +kernel) ⟨p10341877742633,p10341877742611,p10341877742507,p10341877731281,p10341877738631,p10341877737307,p10341877741873,p10341877667579,True.intro⟩ (by decide +kernel)

theorem span3215879 {m : ℕ} (lo : 3215879 ≤ m) (hi : m < 3215893) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215879
  · simpa only [same] using at3215879
  · exact False.elim (no_prime_in_gap (start:=3215880) (ds:=[2,47,2,3,2,5,2,839,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3215893 : List Entry := [⟨2,4,7,10341967787279⟩,⟨3,12,4,10341967787299⟩,⟨11,9,5,10341967787401⟩,⟨27,5,6,10341967787407⟩,⟨2,10,10,10341967784371⟩,⟨3,3,8,10341967787009⟩,⟨11,13,12,10341967766491⟩,⟨27,18,11,10341967776971⟩]
private theorem at3215893 : Packed 3215893 :=
  packed_of_table table3215893 (by decide +kernel) ⟨p10341967787279,p10341967787299,p10341967787401,p10341967787407,p10341967784371,p10341967787009,p10341967766491,p10341967776971,True.intro⟩ (by decide +kernel)

theorem span3215893 {m : ℕ} (lo : 3215893 ≤ m) (hi : m < 3215899) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215893
  · simpa only [same] using at3215893
  · exact False.elim (no_prime_in_gap (start:=3215894) (ds:=[2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)

private def table3215899 : List Entry := [⟨2,4,2,10342006378199⟩,⟨3,11,6,10342006378051⟩,⟨11,9,5,10342006378153⟩,⟨27,10,3,10342006378169⟩,⟨2,8,10,10342006375157⟩,⟨3,6,7,10342006378027⟩,⟨11,18,4,10342006375619⟩,⟨27,13,9,10342006376839⟩]
private theorem at3215899 : Packed 3215899 :=
  packed_of_table table3215899 (by decide +kernel) ⟨p10342006378199,p10342006378051,p10342006378153,p10342006378169,p10342006375157,p10342006378027,p10342006375619,p10342006376839,True.intro⟩ (by decide +kernel)

theorem span3215899 {m : ℕ} (lo : 3215899 ≤ m) (hi : m < 3215903) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215899
  · simpa only [same] using at3215899
  · exact False.elim (no_prime_in_gap (start:=3215900) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215903 : List Entry := [⟨2,2,7,10342032105241⟩,⟨3,5,6,10342032105343⟩,⟨11,15,4,10342032104801⟩,⟨27,14,9,10342032103903⟩,⟨2,16,2,10342032104423⟩,⟨3,6,10,10342032102379⟩,⟨11,25,3,10342032030391⟩,⟨27,18,5,10342032102827⟩]
private theorem at3215903 : Packed 3215903 :=
  packed_of_table table3215903 (by decide +kernel) ⟨p10342032105241,p10342032105343,p10342032104801,p10342032103903,p10342032104423,p10342032102379,p10342032030391,p10342032102827,True.intro⟩ (by decide +kernel)

theorem span3215903 {m : ℕ} (lo : 3215903 ≤ m) (hi : m < 3215911) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215903
  · simpa only [same] using at3215903
  · exact False.elim (no_prime_in_gap (start:=3215904) (ds:=[2,5,2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private def table3215911 : List Entry := [⟨2,14,4,10342083559537⟩,⟨3,6,7,10342083559747⟩,⟨11,15,10,10342083556297⟩,⟨27,12,8,10342083559363⟩,⟨2,20,11,10342083545237⟩,⟨3,22,6,10342083542149⟩,⟨11,10,12,10342083539141⟩,⟨27,19,9,10342083554611⟩]
private theorem at3215911 : Packed 3215911 :=
  packed_of_table table3215911 (by decide +kernel) ⟨p10342083559537,p10342083559747,p10342083556297,p10342083559363,p10342083545237,p10342083542149,p10342083539141,p10342083554611,True.intro⟩ (by decide +kernel)

theorem span3215911 {m : ℕ} (lo : 3215911 ≤ m) (hi : m < 3215923) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215911
  · simpa only [same] using at3215911
  · exact False.elim (no_prime_in_gap (start:=3215912) (ds:=[2,3,2,5,2,41,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3215923 : List Entry := [⟨2,4,5,10342160741903⟩,⟨3,9,2,10342160741897⟩,⟨11,16,3,10342160740949⟩,⟨27,6,7,10342160741779⟩,⟨2,13,8,10342160741257⟩,⟨3,10,6,10342160741813⟩,⟨11,18,4,10342160739347⟩,⟨27,11,9,10342160740711⟩]
private theorem at3215923 : Packed 3215923 :=
  packed_of_table table3215923 (by decide +kernel) ⟨p10342160741903,p10342160741897,p10342160740949,p10342160741779,p10342160741257,p10342160741813,p10342160739347,p10342160740711,True.intro⟩ (by decide +kernel)

theorem span3215923 {m : ℕ} (lo : 3215923 ≤ m) (hi : m < 3215939) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215923
  · simpa only [same] using at3215923
  · exact False.elim (no_prime_in_gap (start:=3215924) (ds:=[2,3,2,11,2,23,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215939 : List Entry := [⟨2,14,4,10342263651337⟩,⟨3,11,3,10342263651631⟩,⟨11,24,5,10342263605339⟩,⟨27,6,7,10342263651571⟩,⟨2,10,8,10342263651227⟩,⟨3,13,6,10342263651427⟩,⟨11,26,9,10342263529183⟩,⟨27,9,11,10342263643793⟩]
private theorem at3215939 : Packed 3215939 :=
  packed_of_table table3215939 (by decide +kernel) ⟨p10342263651337,p10342263651631,p10342263605339,p10342263651571,p10342263651227,p10342263651427,p10342263529183,p10342263643793,True.intro⟩ (by decide +kernel)

theorem span3215939 {m : ℕ} (lo : 3215939 ≤ m) (hi : m < 3215963) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215939
  · simpa only [same] using at3215939
  · exact False.elim (no_prime_in_gap (start:=3215940) (ds:=[2,17,2,3,2,5,2,7,2,3,2,601,2,13,2,3,2,271,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
