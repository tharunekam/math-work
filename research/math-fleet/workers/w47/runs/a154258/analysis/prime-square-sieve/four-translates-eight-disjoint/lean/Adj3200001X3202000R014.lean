import AdjacentEightKernel
import Adj3200001X3202000P042
import Adj3200001X3202000P041

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3202000

private def table3201929 : List Entry := [⟨2,10,2,10252349320987⟩,⟨3,11,6,10252349320891⟩,⟨11,9,7,10252349320849⟩,⟨27,5,9,10252349319907⟩,⟨2,14,4,10252349320657⟩,⟨3,6,10,10252349318011⟩,⟨11,15,13,10252349266153⟩,⟨27,18,11,10252349310563⟩]
private theorem at3201929 : Packed 3201929 :=
  packed_of_table table3201929 (by decide +kernel) ⟨p10252349320987,p10252349320891,p10252349320849,p10252349319907,p10252349320657,p10252349318011,p10252349266153,p10252349310563,True.intro⟩ (by decide +kernel)

theorem span3201929 {m : ℕ} (lo : 3201929 ≤ m) (hi : m < 3201931) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201929
  · simpa only [same] using at3201929
  · exact False.elim (no_prime_in_gap (start:=3201930) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3201931 : List Entry := [⟨2,14,4,10252362128377⟩,⟨3,13,3,10252362128527⟩,⟨11,9,2,10252362128737⟩,⟨27,7,6,10252362128711⟩,⟨2,22,8,10252362110611⟩,⟨3,18,7,10252362126011⟩,⟨11,15,5,10252362128137⟩,⟨27,5,9,10252362127627⟩]
private theorem at3201931 : Packed 3201931 :=
  packed_of_table table3201931 (by decide +kernel) ⟨p10252362128377,p10252362128527,p10252362128737,p10252362128711,p10252362110611,p10252362126011,p10252362128137,p10252362127627,True.intro⟩ (by decide +kernel)

theorem span3201931 {m : ℕ} (lo : 3201931 ≤ m) (hi : m < 3201941) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201931
  · simpa only [same] using at3201931
  · exact False.elim (no_prime_in_gap (start:=3201932) (ds:=[2,3,2,5,2,19,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201941 : List Entry := [⟨2,8,10,10252426164437⟩,⟨3,7,6,10252426167407⟩,⟨11,12,5,10252426167323⟩,⟨27,13,9,10252426166119⟩,⟨2,23,4,10252426138817⟩,⟨3,6,7,10252426167307⟩,⟨11,9,8,10252426167017⟩,⟨27,18,2,10252426164923⟩]
private theorem at3201941 : Packed 3201941 :=
  packed_of_table table3201941 (by decide +kernel) ⟨p10252426164437,p10252426167407,p10252426167323,p10252426166119,p10252426138817,p10252426167307,p10252426167017,p10252426164923,True.intro⟩ (by decide +kernel)

theorem span3201941 {m : ℕ} (lo : 3201941 ≤ m) (hi : m < 3201971) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201941
  · simpa only [same] using at3201941
  · exact False.elim (no_prime_in_gap (start:=3201942) (ds:=[2,37,2,3,2,7,2,79,2,3,2,89,2,5,2,3,2,31,2,7,2,3,2,5,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201971 : List Entry := [⟨2,10,7,10252618284619⟩,⟨3,11,3,10252618284751⟩,⟨11,12,2,10252618284707⟩,⟨27,17,6,10252618283207⟩,⟨2,4,13,10252618230551⟩,⟨3,21,4,10252618273889⟩,⟨11,15,8,10252618283801⟩,⟨27,9,10,10252618281809⟩]
private theorem at3201971 : Packed 3201971 :=
  packed_of_table table3201971 (by decide +kernel) ⟨p10252618284619,p10252618284751,p10252618284707,p10252618283207,p10252618230551,p10252618273889,p10252618283801,p10252618281809,True.intro⟩ (by decide +kernel)

theorem span3201971 {m : ℕ} (lo : 3201971 ≤ m) (hi : m < 3201973) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201971
  · simpa only [same] using at3201971
  · exact False.elim (no_prime_in_gap (start:=3201972) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3201973 : List Entry := [⟨2,4,5,10252631092703⟩,⟨3,10,3,10252631092673⟩,⟨11,12,7,10252631092427⟩,⟨27,9,2,10252631092721⟩,⟨2,17,10,10252631088109⟩,⟨3,5,6,10252631092663⟩,⟨11,2,9,10252631091583⟩,⟨27,3,11,10252631084833⟩]
private theorem at3201973 : Packed 3201973 :=
  packed_of_table table3201973 (by decide +kernel) ⟨p10252631092703,p10252631092673,p10252631092427,p10252631092721,p10252631088109,p10252631092663,p10252631091583,p10252631084833,True.intro⟩ (by decide +kernel)

theorem span3201973 {m : ℕ} (lo : 3201973 ≤ m) (hi : m < 3201983) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201973
  · simpa only [same] using at3201973
  · exact False.elim (no_prime_in_gap (start:=3201974) (ds:=[2,3,2,29,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3201983 : List Entry := [⟨2,17,5,10252695130669⟩,⟨3,5,3,10252695132283⟩,⟨11,10,6,10252695132181⟩,⟨27,3,10,10252695129289⟩,⟨2,4,11,10252695124367⟩,⟨3,12,4,10252695132139⟩,⟨11,6,8,10252695131851⟩,⟨27,22,12,10252695093869⟩]
private theorem at3201983 : Packed 3201983 :=
  packed_of_table table3201983 (by decide +kernel) ⟨p10252695130669,p10252695132283,p10252695132181,p10252695129289,p10252695124367,p10252695132139,p10252695131851,p10252695093869,True.intro⟩ (by decide +kernel)

theorem span3201983 {m : ℕ} (lo : 3201983 ≤ m) (hi : m < 3202001) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3201983
  · simpa only [same] using at3201983
  · exact False.elim (no_prime_in_gap (start:=3201984) (ds:=[2,5,2,3,2,7,2,13,2,3,2,5,2,67,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3202000
