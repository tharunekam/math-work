import AdjacentEightKernel
import Adj3200001X3220000P307
import Adj3200001X3220000P308

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3218069 : List Entry := [⟨2,5,4,10355968088749⟩,⟨3,2,6,10355968088699⟩,⟨11,3,8,10355968088329⟩,⟨27,17,3,10355968087187⟩,⟨2,4,7,10355968088591⟩,⟨3,11,9,10355968087519⟩,⟨11,24,2,10355968042403⟩,⟨27,18,10,10355968083179⟩]
private theorem at3218069 : Packed 3218069 :=
  packed_of_table table3218069 (by decide +kernel) ⟨p10355968088749,p10355968088699,p10355968088329,p10355968087187,p10355968088591,p10355968087519,p10355968042403,p10355968083179,True.intro⟩ (by decide +kernel)

theorem span3218069 {m : ℕ} (lo : 3218069 ≤ m) (hi : m < 3218081) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218069
  · simpa only [same] using at3218069
  · exact False.elim (no_prime_in_gap (start:=3218070) (ds:=[2,251,2,3,2,5,2,43,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218081 : List Entry := [⟨2,8,5,10356045322517⟩,⟨3,13,3,10356045322327⟩,⟨11,15,7,10356045321793⟩,⟨27,17,6,10356045320927⟩,⟨2,7,8,10356045322109⟩,⟨3,10,9,10356045321353⟩,⟨11,9,11,10356045314617⟩,⟨27,18,2,10356045320003⟩]
private theorem at3218081 : Packed 3218081 :=
  packed_of_table table3218081 (by decide +kernel) ⟨p10356045322517,p10356045322327,p10356045321793,p10356045320927,p10356045322109,p10356045321353,p10356045314617,p10356045320003,True.intro⟩ (by decide +kernel)

theorem span3218081 {m : ℕ} (lo : 3218081 ≤ m) (hi : m < 3218093) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218081
  · simpa only [same] using at3218081
  · exact False.elim (no_prime_in_gap (start:=3218082) (ds:=[2,11,2,3,2,19,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218093 : List Entry := [⟨2,10,10,10356122553571⟩,⟨3,5,9,10356122555491⟩,⟨11,20,3,10356122549891⟩,⟨27,18,7,10356122553923⟩,⟨2,4,13,10356122502359⟩,⟨3,17,6,10356122554991⟩,⟨11,13,12,10356122535691⟩,⟨27,3,11,10356122548753⟩]
private theorem at3218093 : Packed 3218093 :=
  packed_of_table table3218093 (by decide +kernel) ⟨p10356122553571,p10356122555491,p10356122549891,p10356122553923,p10356122502359,p10356122554991,p10356122535691,p10356122548753,True.intro⟩ (by decide +kernel)

theorem span3218093 {m : ℕ} (lo : 3218093 ≤ m) (hi : m < 3218119) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218093
  · simpa only [same] using at3218093
  · exact False.elim (no_prime_in_gap (start:=3218094) (ds:=[2,5,2,3,2,1523,2,29,2,3,2,5,2,53,2,3,2,13,2,223,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3218119 : List Entry := [⟨2,2,5,10356289898137⟩,⟨3,5,9,10356289897003⟩,⟨11,9,8,10356289897697⟩,⟨27,14,6,10356289897747⟩,⟨2,4,7,10356289897991⟩,⟨3,15,10,10356289894529⟩,⟨11,18,2,10356289895587⟩,⟨27,22,3,10356289880473⟩]
private theorem at3218119 : Packed 3218119 :=
  packed_of_table table3218119 (by decide +kernel) ⟨p10356289898137,p10356289897003,p10356289897697,p10356289897747,p10356289897991,p10356289894529,p10356289895587,p10356289880473,True.intro⟩ (by decide +kernel)

theorem span3218119 {m : ℕ} (lo : 3218119 ≤ m) (hi : m < 3218123) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218119
  · simpa only [same] using at3218119
  · exact False.elim (no_prime_in_gap (start:=3218120) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218123 : List Entry := [⟨2,4,5,10356315643103⟩,⟨3,11,9,10356315641887⟩,⟨11,20,3,10356315636371⟩,⟨27,12,8,10356315642571⟩,⟨2,7,7,10356315642949⟩,⟨3,3,11,10356315635209⟩,⟨11,10,12,10356315622349⟩,⟨27,6,13,10356315588859⟩]
private theorem at3218123 : Packed 3218123 :=
  packed_of_table table3218123 (by decide +kernel) ⟨p10356315643103,p10356315641887,p10356315636371,p10356315642571,p10356315642949,p10356315635209,p10356315622349,p10356315588859,True.intro⟩ (by decide +kernel)

theorem span3218123 {m : ℕ} (lo : 3218123 ≤ m) (hi : m < 3218143) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218123
  · simpa only [same] using at3218123
  · exact False.elim (no_prime_in_gap (start:=3218124) (ds:=[2,5,2,3,2,349,2,7,2,3,2,5,2,13,2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private def table3218143 : List Entry := [⟨2,13,4,10356444368209⟩,⟨3,6,8,10356444368003⟩,⟨11,15,7,10356444367681⟩,⟨27,2,9,10356444367319⟩,⟨2,4,11,10356444360527⟩,⟨3,19,3,10356444364267⟩,⟨11,18,10,10356444362851⟩,⟨27,14,12,10356444347363⟩]
private theorem at3218143 : Packed 3218143 :=
  packed_of_table table3218143 (by decide +kernel) ⟨p10356444368209,p10356444368003,p10356444367681,p10356444367319,p10356444360527,p10356444364267,p10356444362851,p10356444347363,True.intro⟩ (by decide +kernel)

theorem span3218143 {m : ℕ} (lo : 3218143 ≤ m) (hi : m < 3218153) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218143
  · simpa only [same] using at3218143
  · exact False.elim (no_prime_in_gap (start:=3218144) (ds:=[2,3,2,1777,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3218153 : List Entry := [⟨2,5,4,10356508731397⟩,⟨3,6,2,10356508731403⟩,⟨11,7,6,10356508731343⟩,⟨27,13,9,10356508730047⟩,⟨2,11,8,10356508730881⟩,⟨3,18,10,10356508725803⟩,⟨11,12,5,10356508731251⟩,⟨27,4,12,10356508710697⟩]
private theorem at3218153 : Packed 3218153 :=
  packed_of_table table3218153 (by decide +kernel) ⟨p10356508731397,p10356508731403,p10356508731343,p10356508730047,p10356508730881,p10356508725803,p10356508731251,p10356508710697,True.intro⟩ (by decide +kernel)

theorem span3218153 {m : ℕ} (lo : 3218153 ≤ m) (hi : m < 3218161) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218153
  · simpa only [same] using at3218153
  · exact False.elim (no_prime_in_gap (start:=3218154) (ds:=[2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3218161 : List Entry := [⟨2,8,5,10356560221877⟩,⟨3,12,8,10356560221339⟩,⟨11,17,6,10356560220271⟩,⟨27,2,9,10356560220791⟩,⟨2,20,14,10356560073029⟩,⟨3,15,11,10356560213393⟩,⟨11,18,10,10356560216323⟩,⟨27,21,2,10356560211001⟩]
private theorem at3218161 : Packed 3218161 :=
  packed_of_table table3218161 (by decide +kernel) ⟨p10356560221877,p10356560221339,p10356560220271,p10356560220791,p10356560073029,p10356560213393,p10356560216323,p10356560211001,True.intro⟩ (by decide +kernel)

theorem span3218161 {m : ℕ} (lo : 3218161 ≤ m) (hi : m < 3218167) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218161
  · simpa only [same] using at3218161
  · exact False.elim (no_prime_in_gap (start:=3218162) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3218167 : List Entry := [⟨2,10,4,10356598839827⟩,⟨3,6,5,10356598839859⟩,⟨11,15,2,10356598839289⟩,⟨27,3,10,10356598836889⟩,⟨2,13,8,10356598839217⟩,⟨3,11,3,10356598839799⟩,⟨11,16,6,10356598838849⟩,⟨27,19,12,10356598814999⟩]
private theorem at3218167 : Packed 3218167 :=
  packed_of_table table3218167 (by decide +kernel) ⟨p10356598839827,p10356598839859,p10356598839289,p10356598836889,p10356598839217,p10356598839799,p10356598838849,p10356598814999,True.intro⟩ (by decide +kernel)

theorem span3218167 {m : ℕ} (lo : 3218167 ≤ m) (hi : m < 3218191) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218167
  · simpa only [same] using at3218167
  · exact False.elim (no_prime_in_gap (start:=3218168) (ds:=[2,3,2,11,2,7,2,3,2,61,2,227,2,3,2,23,2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3218191 : List Entry := [⟨2,13,8,10356753311809⟩,⟨3,11,3,10356753312391⟩,⟨11,15,4,10356753311873⟩,⟨27,5,6,10356753312439⟩,⟨2,7,11,10356753304549⟩,⟨3,9,7,10356753312281⟩,⟨11,16,9,10356753310349⟩,⟨27,18,5,10356753309899⟩]
private theorem at3218191 : Packed 3218191 :=
  packed_of_table table3218191 (by decide +kernel) ⟨p10356753311809,p10356753312391,p10356753311873,p10356753312439,p10356753304549,p10356753312281,p10356753310349,p10356753309899,True.intro⟩ (by decide +kernel)

theorem span3218191 {m : ℕ} (lo : 3218191 ≤ m) (hi : m < 3218207) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3218191
  · simpa only [same] using at3218191
  · exact False.elim (no_prime_in_gap (start:=3218192) (ds:=[2,3,2,5,2,389,2,3,2,7,2,31,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
