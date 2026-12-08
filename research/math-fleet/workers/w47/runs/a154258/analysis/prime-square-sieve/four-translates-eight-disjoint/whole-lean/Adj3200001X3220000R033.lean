import AdjacentEightKernel
import Adj3200001X3220000P231
import Adj3200001X3220000P232

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3204739 : List Entry := [⟨2,10,2,10270352058067⟩,⟨3,9,7,10270352057921⟩,⟨11,8,3,10270352058107⟩,⟨27,13,6,10270352057851⟩,⟨2,19,4,10270352053933⟩,⟨3,5,9,10270352056963⟩,⟨11,12,5,10270352057963⟩,⟨27,15,10,10270352054513⟩]
private theorem at3204739 : Packed 3204739 :=
  packed_of_table table3204739 (by decide +kernel) ⟨p10270352058067,p10270352057921,p10270352058107,p10270352057851,p10270352053933,p10270352056963,p10270352057963,p10270352054513,True.intro⟩ (by decide +kernel)

theorem span3204739 {m : ℕ} (lo : 3204739 ≤ m) (hi : m < 3204767) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204739
  · simpa only [same] using at3204739
  · exact False.elim (no_prime_in_gap (start:=3204740) (ds:=[2,3,2,163,2,5,2,3,2,19,2,11,2,3,2,5,2,61,2,3,2,7,2,1483,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204767 : List Entry := [⟨2,5,4,10270531524277⟩,⟨3,7,9,10270531523123⟩,⟨11,9,5,10270531524241⟩,⟨27,15,7,10270531523537⟩,⟨2,4,13,10270531469999⟩,⟨3,6,11,10270531516363⟩,⟨11,16,6,10270531523249⟩,⟨27,26,3,10270531402919⟩]
private theorem at3204767 : Packed 3204767 :=
  packed_of_table table3204767 (by decide +kernel) ⟨p10270531524277,p10270531523123,p10270531524241,p10270531523537,p10270531469999,p10270531516363,p10270531523249,p10270531402919,True.intro⟩ (by decide +kernel)

theorem span3204767 {m : ℕ} (lo : 3204767 ≤ m) (hi : m < 3204769) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204767
  · simpa only [same] using at3204767
  · exact False.elim (no_prime_in_gap (start:=3204768) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3204769 : List Entry := [⟨2,2,7,10270544343193⟩,⟨3,9,2,10270544343329⟩,⟨11,8,6,10270544343287⟩,⟨27,3,10,10270544340361⟩,⟨2,17,5,10270544341741⟩,⟨3,12,4,10270544343211⟩,⟨11,15,8,10270544342321⟩,⟨27,19,3,10270544339203⟩]
private theorem at3204769 : Packed 3204769 :=
  packed_of_table table3204769 (by decide +kernel) ⟨p10270544343193,p10270544343329,p10270544343287,p10270544340361,p10270544341741,p10270544343211,p10270544342321,p10270544339203,True.intro⟩ (by decide +kernel)

theorem span3204769 {m : ℕ} (lo : 3204769 ≤ m) (hi : m < 3204779) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204769
  · simpa only [same] using at3204769
  · exact False.elim (no_prime_in_gap (start:=3204770) (ds:=[2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204779 : List Entry := [⟨2,5,4,10270608438829⟩,⟨3,3,5,10270608438817⟩,⟨11,8,6,10270608438767⟩,⟨27,15,7,10270608438089⟩,⟨2,10,13,10270608384499⟩,⟨3,11,3,10270608438751⟩,⟨11,6,8,10270608438403⟩,⟨27,9,11,10270608430913⟩]
private theorem at3204779 : Packed 3204779 :=
  packed_of_table table3204779 (by decide +kernel) ⟨p10270608438829,p10270608438817,p10270608438767,p10270608438089,p10270608384499,p10270608438751,p10270608438403,p10270608430913,True.intro⟩ (by decide +kernel)

theorem span3204779 {m : ℕ} (lo : 3204779 ≤ m) (hi : m < 3204781) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204779
  · simpa only [same] using at3204779
  · exact False.elim (no_prime_in_gap (start:=3204780) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3204781 : List Entry := [⟨2,10,4,10270621257899⟩,⟨3,15,10,10270621254329⟩,⟨11,3,8,10270621257529⟩,⟨27,14,3,10270621257607⟩,⟨2,17,5,10270621256341⟩,⟨3,22,12,10270621219517⟩,⟨11,16,6,10270621256921⟩,⟨27,18,11,10270621247483⟩]
private theorem at3204781 : Packed 3204781 :=
  packed_of_table table3204781 (by decide +kernel) ⟨p10270621257899,p10270621254329,p10270621257529,p10270621257607,p10270621256341,p10270621219517,p10270621256921,p10270621247483,True.intro⟩ (by decide +kernel)

theorem span3204781 {m : ℕ} (lo : 3204781 ≤ m) (hi : m < 3204791) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204781
  · simpa only [same] using at3204781
  · exact False.elim (no_prime_in_gap (start:=3204782) (ds:=[2,3,2,5,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204791 : List Entry := [⟨2,2,4,10270685353673⟩,⟨3,3,5,10270685353657⟩,⟨11,15,2,10270685353081⟩,⟨27,5,6,10270685353639⟩,⟨2,11,8,10270685353153⟩,⟨3,13,3,10270685353447⟩,⟨11,18,11,10270685343187⟩,⟨27,7,9,10270685352539⟩]
private theorem at3204791 : Packed 3204791 :=
  packed_of_table table3204791 (by decide +kernel) ⟨p10270685353673,p10270685353657,p10270685353081,p10270685353639,p10270685353153,p10270685353447,p10270685343187,p10270685352539,True.intro⟩ (by decide +kernel)

theorem span3204791 {m : ℕ} (lo : 3204791 ≤ m) (hi : m < 3204809) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204791
  · simpa only [same] using at3204791
  · exact False.elim (no_prime_in_gap (start:=3204792) (ds:=[2,79,2,3,2,23,2,13,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204809 : List Entry := [⟨2,8,5,10270800726437⟩,⟨3,9,2,10270800726449⟩,⟨11,3,8,10270800726049⟩,⟨27,14,3,10270800726127⟩,⟨2,2,7,10270800726313⟩,⟨3,11,6,10270800726331⟩,⟨11,21,4,10270800715537⟩,⟨27,5,9,10270800725347⟩]
private theorem at3204809 : Packed 3204809 :=
  packed_of_table table3204809 (by decide +kernel) ⟨p10270800726437,p10270800726449,p10270800726049,p10270800726127,p10270800726313,p10270800726331,p10270800715537,p10270800725347,True.intro⟩ (by decide +kernel)

theorem span3204809 {m : ℕ} (lo : 3204809 ≤ m) (hi : m < 3204827) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204809
  · simpa only [same] using at3204809
  · exact False.elim (no_prime_in_gap (start:=3204810) (ds:=[2,31,2,3,2,5,2,7,2,3,2,59,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3204827 : List Entry := [⟨2,10,4,10270916099867⟩,⟨3,9,2,10270916099897⟩,⟨11,15,7,10270916099161⟩,⟨27,2,6,10270916099891⟩,⟨2,23,10,10270916068249⟩,⟨3,13,9,10270916098543⟩,⟨11,5,12,10270916079199⟩,⟨27,11,3,10270916099863⟩]
private theorem at3204827 : Packed 3204827 :=
  packed_of_table table3204827 (by decide +kernel) ⟨p10270916099867,p10270916099897,p10270916099161,p10270916099891,p10270916068249,p10270916098543,p10270916079199,p10270916099863,True.intro⟩ (by decide +kernel)

theorem span3204827 {m : ℕ} (lo : 3204827 ≤ m) (hi : m < 3204853) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204827
  · simpa only [same] using at3204827
  · exact False.elim (no_prime_in_gap (start:=3204828) (ds:=[2,37,2,3,2,43,2,5,2,3,2,11,2,137,2,3,2,5,2,41,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3204853 : List Entry := [⟨2,7,10,10271082748573⟩,⟨3,6,2,10271082751603⟩,⟨11,9,4,10271082751577⟩,⟨27,15,7,10271082750857⟩,⟨2,4,11,10271082743687⟩,⟨3,17,3,10271082750011⟩,⟨11,12,5,10271082751451⟩,⟨27,16,12,10271082729913⟩]
private theorem at3204853 : Packed 3204853 :=
  packed_of_table table3204853 (by decide +kernel) ⟨p10271082748573,p10271082751603,p10271082751577,p10271082750857,p10271082743687,p10271082750011,p10271082751451,p10271082729913,True.intro⟩ (by decide +kernel)

theorem span3204853 {m : ℕ} (lo : 3204853 ≤ m) (hi : m < 3204871) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204853
  · simpa only [same] using at3204853
  · exact False.elim (no_prime_in_gap (start:=3204854) (ds:=[2,3,2,17,2,7,2,3,2,19,2,5,2,3,2,71,2]) (by decide +kernel) (by omega) hi prime)

private def table3204871 : List Entry := [⟨2,7,4,10271198126621⟩,⟨3,11,6,10271198126491⟩,⟨11,8,3,10271198126627⟩,⟨27,2,9,10271198125511⟩,⟨2,10,2,10271198126587⟩,⟨3,6,7,10271198126467⟩,⟨11,9,8,10271198126177⟩,⟨27,18,5,10271198124059⟩]
private theorem at3204871 : Packed 3204871 :=
  packed_of_table table3204871 (by decide +kernel) ⟨p10271198126621,p10271198126491,p10271198126627,p10271198125511,p10271198126587,p10271198126467,p10271198126177,p10271198124059,True.intro⟩ (by decide +kernel)

theorem span3204871 {m : ℕ} (lo : 3204871 ≤ m) (hi : m < 3204893) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3204871
  · simpa only [same] using at3204871
  · exact False.elim (no_prime_in_gap (start:=3204872) (ds:=[2,3,2,5,2,13,2,3,2,1549,2,11,2,3,2,7,2,23,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
