import AdjacentEightKernel
import Adj3200001X3220000P255

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3208847 : List Entry := [⟨2,4,2,10296699069407⟩,⟨3,9,5,10296699069353⟩,⟨11,10,3,10296699069361⟩,⟨27,24,8,10296699022627⟩,⟨2,7,7,10296699069229⟩,⟨3,17,9,10296699066659⟩,⟨11,5,12,10296699048679⟩,⟨27,26,6,10296698947979⟩]
private theorem at3208847 : Packed 3208847 :=
  packed_of_table table3208847 (by decide +kernel) ⟨p10296699069407,p10296699069353,p10296699069361,p10296699022627,p10296699069229,p10296699066659,p10296699048679,p10296698947979,True.intro⟩ (by decide +kernel)

theorem span3208847 {m : ℕ} (lo : 3208847 ≤ m) (hi : m < 3208859) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208847
  · simpa only [same] using at3208847
  · exact False.elim (no_prime_in_gap (start:=3208848) (ds:=[2,7,2,3,2,19,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208859 : List Entry := [⟨2,10,7,10296776081659⟩,⟨3,19,9,10296776076547⟩,⟨11,9,2,10296776081857⟩,⟨27,2,6,10296776081843⟩,⟨2,14,4,10296776081497⟩,⟨3,21,10,10296776067913⟩,⟨11,15,5,10296776081257⟩,⟨27,13,3,10296776081671⟩]
private theorem at3208859 : Packed 3208859 :=
  packed_of_table table3208859 (by decide +kernel) ⟨p10296776081659,p10296776076547,p10296776081857,p10296776081843,p10296776081497,p10296776067913,p10296776081257,p10296776081671,True.intro⟩ (by decide +kernel)

theorem span3208859 {m : ℕ} (lo : 3208859 ≤ m) (hi : m < 3208867) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208859
  · simpa only [same] using at3208859
  · exact False.elim (no_prime_in_gap (start:=3208860) (ds:=[2,73,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3208867 : List Entry := [⟨2,16,10,10296827419679⟩,⟨3,3,4,10296827423681⟩,⟨11,17,3,10296827422099⟩,⟨27,9,7,10296827423513⟩,⟨2,4,11,10296827415767⟩,⟨3,13,9,10296827422303⟩,⟨11,5,12,10296827402959⟩,⟨27,18,5,10296827421107⟩]
private theorem at3208867 : Packed 3208867 :=
  packed_of_table table3208867 (by decide +kernel) ⟨p10296827419679,p10296827423681,p10296827422099,p10296827423513,p10296827415767,p10296827422303,p10296827402959,p10296827421107,True.intro⟩ (by decide +kernel)

theorem span3208867 {m : ℕ} (lo : 3208867 ≤ m) (hi : m < 3208873) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208867
  · simpa only [same] using at3208867
  · exact False.elim (no_prime_in_gap (start:=3208868) (ds:=[2,3,2,101,2]) (by decide +kernel) (by omega) hi prime)

private def table3208873 : List Entry := [⟨2,2,4,10296865930121⟩,⟨3,9,7,10296865929929⟩,⟨11,18,5,10296865927531⟩,⟨27,11,6,10296865930003⟩,⟨2,7,8,10296865929677⟩,⟨3,15,2,10296865929521⟩,⟨11,12,13,10296865875707⟩,⟨27,19,3,10296865925971⟩]
private theorem at3208873 : Packed 3208873 :=
  packed_of_table table3208873 (by decide +kernel) ⟨p10296865930121,p10296865929929,p10296865927531,p10296865930003,p10296865929677,p10296865929521,p10296865875707,p10296865925971,True.intro⟩ (by decide +kernel)

theorem span3208873 {m : ℕ} (lo : 3208873 ≤ m) (hi : m < 3208883) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208873
  · simpa only [same] using at3208873
  · exact False.elim (no_prime_in_gap (start:=3208874) (ds:=[2,3,2,7,2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208883 : List Entry := [⟨2,4,2,10296930107687⟩,⟨3,14,3,10296930107311⟩,⟨11,15,7,10296930106921⟩,⟨27,3,8,10296930107273⟩,⟨2,17,5,10296930106069⟩,⟨3,10,9,10296930106481⟩,⟨11,9,10,10296930104641⟩,⟨27,13,12,10296930086747⟩]
private theorem at3208883 : Packed 3208883 :=
  packed_of_table table3208883 (by decide +kernel) ⟨p10296930107687,p10296930107311,p10296930106921,p10296930107273,p10296930106069,p10296930106481,p10296930104641,p10296930086747,True.intro⟩ (by decide +kernel)

theorem span3208883 {m : ℕ} (lo : 3208883 ≤ m) (hi : m < 3208889) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208883
  · simpa only [same] using at3208883
  · exact False.elim (no_prime_in_gap (start:=3208884) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208889 : List Entry := [⟨2,10,5,10296968614243⟩,⟨3,11,9,10296968613079⟩,⟨11,3,8,10296968613889⟩,⟨27,14,6,10296968613907⟩,⟨2,2,10,10296968611297⟩,⟨3,18,7,10296968611571⟩,⟨11,15,2,10296968613721⟩,⟨27,21,4,10296968603393⟩]
private theorem at3208889 : Packed 3208889 :=
  packed_of_table table3208889 (by decide +kernel) ⟨p10296968614243,p10296968613079,p10296968613889,p10296968613907,p10296968611297,p10296968611571,p10296968613721,p10296968603393,True.intro⟩ (by decide +kernel)

theorem span3208889 {m : ℕ} (lo : 3208889 ≤ m) (hi : m < 3208913) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208889
  · simpa only [same] using at3208889
  · exact False.elim (no_prime_in_gap (start:=3208890) (ds:=[2,7,2,3,2,5,2,719,2,3,2,79,2,17,2,3,2,13,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3208913 : List Entry := [⟨2,11,4,10297122641473⟩,⟨3,9,5,10297122641513⟩,⟨11,16,3,10297122640589⟩,⟨27,6,7,10297122641419⟩,⟨2,23,2,10297122612913⟩,⟨3,7,9,10297122640403⟩,⟨11,10,12,10297122620789⟩,⟨27,12,8,10297122641011⟩]
private theorem at3208913 : Packed 3208913 :=
  packed_of_table table3208913 (by decide +kernel) ⟨p10297122641473,p10297122641513,p10297122640589,p10297122641419,p10297122612913,p10297122640403,p10297122620789,p10297122641011,True.intro⟩ (by decide +kernel)

theorem span3208913 {m : ℕ} (lo : 3208913 ≤ m) (hi : m < 3208921) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208913
  · simpa only [same] using at3208913
  · exact False.elim (no_prime_in_gap (start:=3208914) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3208921 : List Entry := [⟨2,2,4,10297173984233⟩,⟨3,3,7,10297173984073⟩,⟨11,4,9,10297173983093⟩,⟨27,7,6,10297173984191⟩,⟨2,17,5,10297173982621⟩,⟨3,12,8,10297173983659⟩,⟨11,18,10,10297173978643⟩,⟨27,13,12,10297173963299⟩]
private theorem at3208921 : Packed 3208921 :=
  packed_of_table table3208921 (by decide +kernel) ⟨p10297173984233,p10297173984073,p10297173983093,p10297173984191,p10297173982621,p10297173983659,p10297173978643,p10297173963299,True.intro⟩ (by decide +kernel)

theorem span3208921 {m : ℕ} (lo : 3208921 ≤ m) (hi : m < 3208927) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208921
  · simpa only [same] using at3208921
  · exact False.elim (no_prime_in_gap (start:=3208922) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3208927 : List Entry := [⟨2,4,5,10297212491303⟩,⟨3,18,13,10297212434459⟩,⟨11,10,3,10297212491281⟩,⟨27,3,8,10297212490913⟩,⟨2,17,10,10297212486709⟩,⟨3,25,6,10297212416243⟩,⟨11,15,2,10297212490729⟩,⟨27,6,11,10297212483427⟩]
private theorem at3208927 : Packed 3208927 :=
  packed_of_table table3208927 (by decide +kernel) ⟨p10297212491303,p10297212434459,p10297212491281,p10297212490913,p10297212486709,p10297212416243,p10297212490729,p10297212483427,True.intro⟩ (by decide +kernel)

theorem span3208927 {m : ℕ} (lo : 3208927 ≤ m) (hi : m < 3208939) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208927
  · simpa only [same] using at3208927
  · exact False.elim (no_prime_in_gap (start:=3208928) (ds:=[2,3,2,11,2,7,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3208939 : List Entry := [⟨2,4,7,10297289505551⟩,⟨3,14,9,10297289504191⟩,⟨11,3,8,10297289505289⟩,⟨27,13,3,10297289505511⟩,⟨2,8,10,10297289502677⟩,⟨3,5,12,10297289484983⟩,⟨11,16,6,10297289504681⟩,⟨27,18,5,10297289503139⟩]
private theorem at3208939 : Packed 3208939 :=
  packed_of_table table3208939 (by decide +kernel) ⟨p10297289505551,p10297289504191,p10297289505289,p10297289505511,p10297289502677,p10297289484983,p10297289504681,p10297289503139,True.intro⟩ (by decide +kernel)

theorem span3208939 {m : ℕ} (lo : 3208939 ≤ m) (hi : m < 3208957) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3208939
  · simpa only [same] using at3208939
  · exact False.elim (no_prime_in_gap (start:=3208940) (ds:=[2,3,2,877,2,5,2,3,2,181,2,59,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
