import AdjacentEightKernel
import Adj3200001X3220000P274
import Adj3200001X3220000P275

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3212093 : List Entry := [⟨2,10,5,10317541440571⟩,⟨3,11,3,10317541440559⟩,⟨11,4,6,10317541440593⟩,⟨27,7,9,10317541439507⟩,⟨2,23,11,10317541404073⟩,⟨3,6,8,10317541440203⟩,⟨11,9,7,10317541440457⟩,⟨27,18,2,10317541438091⟩]
private theorem at3212093 : Packed 3212093 :=
  packed_of_table table3212093 (by decide +kernel) ⟨p10317541440571,p10317541440559,p10317541440593,p10317541439507,p10317541404073,p10317541440203,p10317541440457,p10317541438091,True.intro⟩ (by decide +kernel)

theorem span3212093 {m : ℕ} (lo : 3212093 ≤ m) (hi : m < 3212101) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212093
  · simpa only [same] using at3212093
  · exact False.elim (no_prime_in_gap (start:=3212094) (ds:=[2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3212101 : List Entry := [⟨2,7,2,10317592834189⟩,⟨3,12,4,10317592834051⟩,⟨11,17,3,10317592832611⟩,⟨27,15,5,10317592833593⟩,⟨2,2,7,10317592834033⟩,⟨3,13,6,10317592833907⟩,⟨11,9,11,10317592826257⟩,⟨27,10,9,10317592833017⟩]
private theorem at3212101 : Packed 3212101 :=
  packed_of_table table3212101 (by decide +kernel) ⟨p10317592834189,p10317592834051,p10317592832611,p10317592833593,p10317592834033,p10317592833907,p10317592826257,p10317592833017,True.intro⟩ (by decide +kernel)

theorem span3212101 {m : ℕ} (lo : 3212101 ≤ m) (hi : m < 3212117) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212101
  · simpa only [same] using at3212101
  · exact False.elim (no_prime_in_gap (start:=3212102) (ds:=[2,3,2,5,2,653,2,3,2,7,2,769,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212117 : List Entry := [⟨2,11,4,10317695621593⟩,⟨3,6,5,10317695621659⟩,⟨11,10,3,10317695621641⟩,⟨27,13,6,10317695621419⟩,⟨2,16,2,10317695620703⟩,⟨3,14,9,10317695620159⟩,⟨11,3,8,10317695621257⟩,⟨27,18,7,10317695618963⟩]
private theorem at3212117 : Packed 3212117 :=
  packed_of_table table3212117 (by decide +kernel) ⟨p10317695621593,p10317695621659,p10317695621641,p10317695621419,p10317695620703,p10317695620159,p10317695621257,p10317695618963,True.intro⟩ (by decide +kernel)

theorem span3212117 {m : ℕ} (lo : 3212117 ≤ m) (hi : m < 3212119) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212117
  · simpa only [same] using at3212117
  · exact False.elim (no_prime_in_gap (start:=3212118) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3212119 : List Entry := [⟨2,2,7,10317708469993⟩,⟨3,6,5,10317708470131⟩,⟨11,9,2,10317708470137⟩,⟨27,10,3,10317708470129⟩,⟨2,13,4,10317708469921⟩,⟨3,11,6,10317708470011⟩,⟨11,15,8,10317708469121⟩,⟨27,3,10,10317708467161⟩]
private theorem at3212119 : Packed 3212119 :=
  packed_of_table table3212119 (by decide +kernel) ⟨p10317708469993,p10317708470131,p10317708470137,p10317708470129,p10317708469921,p10317708470011,p10317708469121,p10317708467161,True.intro⟩ (by decide +kernel)

theorem span3212119 {m : ℕ} (lo : 3212119 ≤ m) (hi : m < 3212123) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212119
  · simpa only [same] using at3212119
  · exact False.elim (no_prime_in_gap (start:=3212120) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212123 : List Entry := [⟨2,11,4,10317734167033⟩,⟨3,17,6,10317734165471⟩,⟨11,12,7,10317734166827⟩,⟨27,7,9,10317734165987⟩,⟨2,13,8,10317734166457⟩,⟨3,18,10,10317734161523⟩,⟨11,16,3,10317734166149⟩,⟨27,3,11,10317734159233⟩]
private theorem at3212123 : Packed 3212123 :=
  packed_of_table table3212123 (by decide +kernel) ⟨p10317734167033,p10317734165471,p10317734166827,p10317734165987,p10317734166457,p10317734161523,p10317734166149,p10317734159233,True.intro⟩ (by decide +kernel)

theorem span3212123 {m : ℕ} (lo : 3212123 ≤ m) (hi : m < 3212147) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212123
  · simpa only [same] using at3212123
  · exact False.elim (no_prime_in_gap (start:=3212124) (ds:=[2,5,2,3,2,269,2,13,2,3,2,5,2,59,2,3,2,307,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212147 : List Entry := [⟨2,4,2,10317888349607⟩,⟨3,5,3,10317888349603⟩,⟨11,15,7,10317888348841⟩,⟨27,12,8,10317888349051⟩,⟨2,10,4,10317888349547⟩,⟨3,21,13,10317888284377⟩,⟨11,16,6,10317888348569⟩,⟨27,6,10,10317888346603⟩]
private theorem at3212147 : Packed 3212147 :=
  packed_of_table table3212147 (by decide +kernel) ⟨p10317888349607,p10317888349603,p10317888348841,p10317888349051,p10317888349547,p10317888284377,p10317888348569,p10317888346603,True.intro⟩ (by decide +kernel)

theorem span3212147 {m : ℕ} (lo : 3212147 ≤ m) (hi : m < 3212173) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212147
  · simpa only [same] using at3212147
  · exact False.elim (no_prime_in_gap (start:=3212148) (ds:=[2,683,2,3,2,7,2,5,2,3,2,19,2,317,2,3,2,5,2,7,2,3,2,53,2]) (by decide +kernel) (by omega) hi prime)

private def table3212173 : List Entry := [⟨2,7,8,10318055381477⟩,⟨3,6,5,10318055381899⟩,⟨11,4,6,10318055381873⟩,⟨27,3,10,10318055378929⟩,⟨2,16,11,10318055373023⟩,⟨3,9,7,10318055381729⟩,⟨11,18,4,10318055379347⟩,⟨27,19,3,10318055377771⟩]
private theorem at3212173 : Packed 3212173 :=
  packed_of_table table3212173 (by decide +kernel) ⟨p10318055381477,p10318055381899,p10318055381873,p10318055378929,p10318055373023,p10318055381729,p10318055379347,p10318055377771,True.intro⟩ (by decide +kernel)

theorem span3212173 {m : ℕ} (lo : 3212173 ≤ m) (hi : m < 3212191) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212173
  · simpa only [same] using at3212173
  · exact False.elim (no_prime_in_gap (start:=3212174) (ds:=[2,3,2,1427,2,347,2,3,2,13,2,5,2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private def table3212191 : List Entry := [⟨2,7,4,10318171020461⟩,⟨3,2,6,10318171020419⟩,⟨11,20,3,10318171013723⟩,⟨27,18,2,10318171017923⟩,⟨2,10,8,10318171019987⟩,⟨3,17,9,10318171017731⟩,⟨11,15,11,10318171011961⟩,⟨27,9,10,10318171017449⟩]
private theorem at3212191 : Packed 3212191 :=
  packed_of_table table3212191 (by decide +kernel) ⟨p10318171020461,p10318171020419,p10318171013723,p10318171017923,p10318171019987,p10318171017731,p10318171011961,p10318171017449,True.intro⟩ (by decide +kernel)

theorem span3212191 {m : ℕ} (lo : 3212191 ≤ m) (hi : m < 3212213) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212191
  · simpa only [same] using at3212191
  · exact False.elim (no_prime_in_gap (start:=3212192) (ds:=[2,3,2,5,2,19,2,3,2,17,2,23,2,3,2,181,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212213 : List Entry := [⟨2,19,8,10318312352749⟩,⟨3,12,4,10318312357219⟩,⟨11,4,6,10318312357313⟩,⟨27,13,3,10318312357159⟩,⟨2,23,10,10318312325689⟩,⟨3,9,7,10318312357169⟩,⟨11,10,9,10318312356169⟩,⟨27,16,12,10318312335673⟩]
private theorem at3212213 : Packed 3212213 :=
  packed_of_table table3212213 (by decide +kernel) ⟨p10318312352749,p10318312357219,p10318312357313,p10318312357159,p10318312325689,p10318312357169,p10318312356169,p10318312335673,True.intro⟩ (by decide +kernel)

theorem span3212213 {m : ℕ} (lo : 3212213 ≤ m) (hi : m < 3212233) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212213
  · simpa only [same] using at3212213
  · exact False.elim (no_prime_in_gap (start:=3212214) (ds:=[2,5,2,3,2,73,2,383,2,3,2,5,2,41,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3212233 : List Entry := [⟨2,17,2,10318440844693⟩,⟨3,12,4,10318440846139⟩,⟨11,6,8,10318440845851⟩,⟨27,9,5,10318440846257⟩,⟨2,10,10,10318440843211⟩,⟨3,3,7,10318440846121⟩,⟨11,20,6,10318440839471⟩,⟨27,11,3,10318440846223⟩]
private theorem at3212233 : Packed 3212233 :=
  packed_of_table table3212233 (by decide +kernel) ⟨p10318440844693,p10318440846139,p10318440845851,p10318440846257,p10318440843211,p10318440846121,p10318440839471,p10318440846223,True.intro⟩ (by decide +kernel)

theorem span3212233 {m : ℕ} (lo : 3212233 ≤ m) (hi : m < 3212257) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212233
  · simpa only [same] using at3212233
  · exact False.elim (no_prime_in_gap (start:=3212234) (ds:=[2,3,2,7,2,137,2,3,2,29,2,5,2,3,2,23,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
