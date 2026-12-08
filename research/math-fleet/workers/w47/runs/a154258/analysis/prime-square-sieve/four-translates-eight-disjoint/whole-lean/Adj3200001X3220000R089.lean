import AdjacentEightKernel
import Adj3200001X3220000P278
import Adj3200001X3220000P279

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3212953 : List Entry := [⟨2,4,2,10323066980207⟩,⟨3,13,9,10323066978823⟩,⟨11,3,8,10323066979777⟩,⟨27,5,6,10323066980167⟩,⟨2,8,7,10323066980021⟩,⟨3,18,5,10323066977603⟩,⟨11,17,3,10323066978619⟩,⟨27,14,12,10323066959123⟩]
private theorem at3212953 : Packed 3212953 :=
  packed_of_table table3212953 (by decide +kernel) ⟨p10323066980207,p10323066978823,p10323066979777,p10323066980167,p10323066980021,p10323066977603,p10323066978619,p10323066959123,True.intro⟩ (by decide +kernel)

theorem span3212953 {m : ℕ} (lo : 3212953 ≤ m) (hi : m < 3212959) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212953
  · simpa only [same] using at3212953
  · exact False.elim (no_prime_in_gap (start:=3212954) (ds:=[2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3212959 : List Entry := [⟨2,4,2,10323105535679⟩,⟨3,6,5,10323105535651⟩,⟨11,8,6,10323105535607⟩,⟨27,15,10,10323105532073⟩,⟨2,5,4,10323105535669⟩,⟨3,11,3,10323105535591⟩,⟨11,9,8,10323105535217⟩,⟨27,19,9,10323105530371⟩]
private theorem at3212959 : Packed 3212959 :=
  packed_of_table table3212959 (by decide +kernel) ⟨p10323105535679,p10323105535651,p10323105535607,p10323105532073,p10323105535669,p10323105535591,p10323105535217,p10323105530371,True.intro⟩ (by decide +kernel)

theorem span3212959 {m : ℕ} (lo : 3212959 ≤ m) (hi : m < 3212971) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212959
  · simpa only [same] using at3212959
  · exact False.elim (no_prime_in_gap (start:=3212960) (ds:=[2,3,2,13,2,5,2,3,2,37,2]) (by decide +kernel) (by omega) hi prime)

private def table3212971 : List Entry := [⟨2,4,7,10323182646671⟩,⟨3,6,5,10323182646811⟩,⟨11,8,6,10323182646767⟩,⟨27,13,3,10323182646631⟩,⟨2,2,8,10323182646401⟩,⟨3,5,9,10323182645683⟩,⟨11,18,4,10323182644259⟩,⟨27,15,10,10323182643233⟩]
private theorem at3212971 : Packed 3212971 :=
  packed_of_table table3212971 (by decide +kernel) ⟨p10323182646671,p10323182646811,p10323182646767,p10323182646631,p10323182646401,p10323182645683,p10323182644259,p10323182643233,True.intro⟩ (by decide +kernel)

theorem span3212971 {m : ℕ} (lo : 3212971 ≤ m) (hi : m < 3212977) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212971
  · simpa only [same] using at3212971
  · exact False.elim (no_prime_in_gap (start:=3212972) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3212977 : List Entry := [⟨2,20,7,10323221195597⟩,⟨3,6,5,10323221202499⟩,⟨11,4,6,10323221202473⟩,⟨27,9,2,10323221202521⟩,⟨2,7,11,10323221194597⟩,⟨3,11,3,10323221202439⟩,⟨11,18,4,10323221199947⟩,⟨27,12,8,10323221201971⟩]
private theorem at3212977 : Packed 3212977 :=
  packed_of_table table3212977 (by decide +kernel) ⟨p10323221195597,p10323221202499,p10323221202473,p10323221202521,p10323221194597,p10323221202439,p10323221199947,p10323221201971,True.intro⟩ (by decide +kernel)

theorem span3212977 {m : ℕ} (lo : 3212977 ≤ m) (hi : m < 3212981) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212977
  · simpa only [same] using at3212977
  · exact False.elim (no_prime_in_gap (start:=3212978) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3212981 : List Entry := [⟨2,8,7,10323246906173⟩,⟨3,6,4,10323246906347⟩,⟨11,3,8,10323246905929⟩,⟨27,5,6,10323246906319⟩,⟨2,17,5,10323246904741⟩,⟨3,18,2,10323246903779⟩,⟨11,16,3,10323246905381⟩,⟨27,20,12,10323246878887⟩]
private theorem at3212981 : Packed 3212981 :=
  packed_of_table table3212981 (by decide +kernel) ⟨p10323246906173,p10323246906347,p10323246905929,p10323246906319,p10323246904741,p10323246903779,p10323246905381,p10323246878887,True.intro⟩ (by decide +kernel)

theorem span3212981 {m : ℕ} (lo : 3212981 ≤ m) (hi : m < 3213011) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3212981
  · simpa only [same] using at3212981
  · exact False.elim (no_prime_in_gap (start:=3212982) (ds:=[2,17,2,3,2,383,2,13,2,3,2,7,2,5,2,3,2,541,2,11,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213011 : List Entry := [⟨2,2,7,10323439685953⟩,⟨3,7,6,10323439686047⟩,⟨11,9,2,10323439686097⟩,⟨27,21,5,10323439675177⟩,⟨2,14,4,10323439685737⟩,⟨3,11,3,10323439686031⟩,⟨11,6,8,10323439685683⟩,⟨27,26,9,10323439563599⟩]
private theorem at3213011 : Packed 3213011 :=
  packed_of_table table3213011 (by decide +kernel) ⟨p10323439685953,p10323439686047,p10323439686097,p10323439675177,p10323439685737,p10323439686031,p10323439685683,p10323439563599,True.intro⟩ (by decide +kernel)

theorem span3213011 {m : ℕ} (lo : 3213011 ≤ m) (hi : m < 3213029) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213011
  · simpa only [same] using at3213011
  · exact False.elim (no_prime_in_gap (start:=3213012) (ds:=[2,83,2,3,2,17,2,53,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213029 : List Entry := [⟨2,8,5,10323555354797⟩,⟨3,9,2,10323555354809⟩,⟨11,4,9,10323555353693⟩,⟨27,6,7,10323555354691⟩,⟨2,10,8,10323555354347⟩,⟨3,2,6,10323555354779⟩,⟨11,23,3,10323555326191⟩,⟨27,18,10,10323555349259⟩]
private theorem at3213029 : Packed 3213029 :=
  packed_of_table table3213029 (by decide +kernel) ⟨p10323555354797,p10323555354809,p10323555353693,p10323555354691,p10323555354347,p10323555354779,p10323555326191,p10323555349259,True.intro⟩ (by decide +kernel)

theorem span3213029 {m : ℕ} (lo : 3213029 ≤ m) (hi : m < 3213059) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213029
  · simpa only [same] using at3213029
  · exact False.elim (no_prime_in_gap (start:=3213030) (ds:=[2,23,2,3,2,5,2,131,2,3,2,13,2,37,2,3,2,41,2,7,2,3,2,61,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213059 : List Entry := [⟨2,2,4,10323748137473⟩,⟨3,13,6,10323748137187⟩,⟨11,20,9,10323748129571⟩,⟨27,17,3,10323748135907⟩,⟨2,10,2,10323748137427⟩,⟨3,6,10,10323748134451⟩,⟨11,7,12,10323748116743⟩,⟨27,18,5,10323748134899⟩]
private theorem at3213059 : Packed 3213059 :=
  packed_of_table table3213059 (by decide +kernel) ⟨p10323748137473,p10323748137187,p10323748129571,p10323748135907,p10323748137427,p10323748134451,p10323748116743,p10323748134899,True.intro⟩ (by decide +kernel)

theorem span3213059 {m : ℕ} (lo : 3213059 ≤ m) (hi : m < 3213073) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213059
  · simpa only [same] using at3213059
  · exact False.elim (no_prime_in_gap (start:=3213060) (ds:=[2,47,2,3,2,5,2,11,2,3,2,19,2]) (by decide +kernel) (by omega) hi prime)

private def table3213073 : List Entry := [⟨2,11,8,10323838102801⟩,⟨3,6,2,10323838103323⟩,⟨11,9,4,10323838103297⟩,⟨27,2,6,10323838103291⟩,⟨2,16,10,10323838099319⟩,⟨3,10,9,10323838102121⟩,⟨11,17,3,10323838101739⟩,⟨27,18,5,10323838100747⟩]
private theorem at3213073 : Packed 3213073 :=
  packed_of_table table3213073 (by decide +kernel) ⟨p10323838102801,p10323838103323,p10323838103297,p10323838103291,p10323838099319,p10323838102121,p10323838101739,p10323838100747,True.intro⟩ (by decide +kernel)

theorem span3213073 {m : ℕ} (lo : 3213073 ≤ m) (hi : m < 3213083) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213073
  · simpa only [same] using at3213073
  · exact False.elim (no_prime_in_gap (start:=3213074) (ds:=[2,3,2,7,2,443,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213083 : List Entry := [⟨2,7,8,10323902364437⟩,⟨3,11,6,10323902364739⟩,⟨11,19,12,10323902339983⟩,⟨27,18,2,10323902362331⟩,⟨2,4,11,10323902356967⟩,⟨3,15,5,10323902364257⟩,⟨11,9,13,10323902310577⟩,⟨27,3,10,10323902361889⟩]
private theorem at3213083 : Packed 3213083 :=
  packed_of_table table3213083 (by decide +kernel) ⟨p10323902364437,p10323902364739,p10323902339983,p10323902362331,p10323902356967,p10323902364257,p10323902310577,p10323902361889,True.intro⟩ (by decide +kernel)

theorem span3213083 {m : ℕ} (lo : 3213083 ≤ m) (hi : m < 3213101) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213083
  · simpa only [same] using at3213083
  · exact False.elim (no_prime_in_gap (start:=3213084) (ds:=[2,5,2,3,2,11,2,7,2,3,2,5,2,911,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
