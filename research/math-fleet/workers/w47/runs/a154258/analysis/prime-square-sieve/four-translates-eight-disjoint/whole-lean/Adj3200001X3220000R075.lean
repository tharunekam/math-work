import AdjacentEightKernel
import Adj3200001X3220000P266
import Adj3200001X3220000P267

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3210847 : List Entry := [⟨2,2,4,10309538457401⟩,⟨3,9,5,10309538457353⟩,⟨11,10,6,10309538457301⟩,⟨27,6,7,10309538457259⟩,⟨2,22,8,10309538439259⟩,⟨3,11,3,10309538457319⟩,⟨11,15,2,10309538456809⟩,⟨27,19,9,10309538452099⟩]
private theorem at3210847 : Packed 3210847 :=
  packed_of_table table3210847 (by decide +kernel) ⟨p10309538457401,p10309538457353,p10309538457301,p10309538457259,p10309538439259,p10309538457319,p10309538456809,p10309538452099,True.intro⟩ (by decide +kernel)

theorem span3210847 {m : ℕ} (lo : 3210847 ≤ m) (hi : m < 3210859) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210847
  · simpa only [same] using at3210847
  · exact False.elim (no_prime_in_gap (start:=3210848) (ds:=[2,3,2,7,2,43,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3210859 : List Entry := [⟨2,5,4,10309615517869⟩,⟨3,15,5,10309615517249⟩,⟨11,10,3,10309615517833⟩,⟨27,17,6,10309615516247⟩,⟨2,4,7,10309615517711⟩,⟨3,3,10,10309615514857⟩,⟨11,24,2,10309615471523⟩,⟨27,9,11,10309615509953⟩]
private theorem at3210859 : Packed 3210859 :=
  packed_of_table table3210859 (by decide +kernel) ⟨p10309615517869,p10309615517249,p10309615517833,p10309615516247,p10309615517711,p10309615514857,p10309615471523,p10309615509953,True.intro⟩ (by decide +kernel)

theorem span3210859 {m : ℕ} (lo : 3210859 ≤ m) (hi : m < 3210863) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210859
  · simpa only [same] using at3210859
  · exact False.elim (no_prime_in_gap (start:=3210860) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210863 : List Entry := [⟨2,11,4,10309641204673⟩,⟨3,5,3,10309641204763⟩,⟨11,7,6,10309641204703⟩,⟨27,6,8,10309641204347⟩,⟨2,8,7,10309641204581⟩,⟨3,9,5,10309641204713⟩,⟨11,4,9,10309641203621⟩,⟨27,21,11,10309641185929⟩]
private theorem at3210863 : Packed 3210863 :=
  packed_of_table table3210863 (by decide +kernel) ⟨p10309641204673,p10309641204763,p10309641204703,p10309641204347,p10309641204581,p10309641204713,p10309641203621,p10309641185929,True.intro⟩ (by decide +kernel)

theorem span3210863 {m : ℕ} (lo : 3210863 ≤ m) (hi : m < 3210871) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210863
  · simpa only [same] using at3210863
  · exact False.elim (no_prime_in_gap (start:=3210864) (ds:=[2,5,2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)

private def table3210871 : List Entry := [⟨2,4,2,10309692578639⟩,⟨3,2,6,10309692578579⟩,⟨11,10,3,10309692578593⟩,⟨27,12,8,10309692578083⟩,⟨2,5,4,10309692578629⟩,⟨3,6,7,10309692578467⟩,⟨11,9,10,10309692575593⟩,⟨27,18,5,10309692576059⟩]
private theorem at3210871 : Packed 3210871 :=
  packed_of_table table3210871 (by decide +kernel) ⟨p10309692578639,p10309692578579,p10309692578593,p10309692578083,p10309692578629,p10309692578467,p10309692575593,p10309692576059,True.intro⟩ (by decide +kernel)

theorem span3210871 {m : ℕ} (lo : 3210871 ≤ m) (hi : m < 3210877) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210871
  · simpa only [same] using at3210871
  · exact False.elim (no_prime_in_gap (start:=3210872) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3210877 : List Entry := [⟨2,10,7,10309731108907⟩,⟨3,18,11,10309731098627⟩,⟨11,15,14,10309730966401⟩,⟨27,3,8,10309731108713⟩,⟨2,16,10,10309731105119⟩,⟨3,22,3,10309731091417⟩,⟨11,27,4,10309730912713⟩,⟨27,25,6,10309731034067⟩]
private theorem at3210877 : Packed 3210877 :=
  packed_of_table table3210877 (by decide +kernel) ⟨p10309731108907,p10309731098627,p10309730966401,p10309731108713,p10309731105119,p10309731091417,p10309730912713,p10309731034067,True.intro⟩ (by decide +kernel)

theorem span3210877 {m : ℕ} (lo : 3210877 ≤ m) (hi : m < 3210881) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210877
  · simpa only [same] using at3210877
  · exact False.elim (no_prime_in_gap (start:=3210878) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210881 : List Entry := [⟨2,10,5,10309756796083⟩,⟨3,6,4,10309756796147⟩,⟨11,9,7,10309756795969⟩,⟨27,19,3,10309756792003⟩,⟨2,8,10,10309756793117⟩,⟨3,13,6,10309756795867⟩,⟨11,3,8,10309756795729⟩,⟨27,15,11,10309756787657⟩]
private theorem at3210881 : Packed 3210881 :=
  packed_of_table table3210881 (by decide +kernel) ⟨p10309756796083,p10309756796147,p10309756795969,p10309756792003,p10309756793117,p10309756795867,p10309756795729,p10309756787657,True.intro⟩ (by decide +kernel)

theorem span3210881 {m : ℕ} (lo : 3210881 ≤ m) (hi : m < 3210917) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210881
  · simpa only [same] using at3210881
  · exact False.elim (no_prime_in_gap (start:=3210882) (ds:=[2,13,2,3,2,31,2,11,2,3,2,7,2,5,2,3,2,47,2,191,2,3,2,5,2,7,2,3,2,11,2,307,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210917 : List Entry := [⟨2,7,8,10309987980437⟩,⟨3,11,9,10309987979647⟩,⟨11,10,6,10309987980781⟩,⟨27,12,4,10309987980763⟩,⟨2,23,2,10309987952233⟩,⟨3,6,10,10309987977859⟩,⟨11,24,5,10309987934507⟩,⟨27,18,7,10309987978163⟩]
private theorem at3210917 : Packed 3210917 :=
  packed_of_table table3210917 (by decide +kernel) ⟨p10309987980437,p10309987979647,p10309987980781,p10309987980763,p10309987952233,p10309987977859,p10309987934507,p10309987978163,True.intro⟩ (by decide +kernel)

theorem span3210917 {m : ℕ} (lo : 3210917 ≤ m) (hi : m < 3210929) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210917
  · simpa only [same] using at3210917
  · exact False.elim (no_prime_in_gap (start:=3210918) (ds:=[2,1097,2,3,2,521,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210929 : List Entry := [⟨2,8,7,10310065042853⟩,⟨3,13,6,10310065042747⟩,⟨11,9,5,10310065042993⟩,⟨27,12,8,10310065042483⟩,⟨2,14,4,10310065042657⟩,⟨3,18,2,10310065040459⟩,⟨11,16,9,10310065040909⟩,⟨27,17,3,10310065041467⟩]
private theorem at3210929 : Packed 3210929 :=
  packed_of_table table3210929 (by decide +kernel) ⟨p10310065042853,p10310065042747,p10310065042993,p10310065042483,p10310065042657,p10310065040459,p10310065040909,p10310065041467,True.intro⟩ (by decide +kernel)

theorem span3210929 {m : ℕ} (lo : 3210929 ≤ m) (hi : m < 3210947) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210929
  · simpa only [same] using at3210929
  · exact False.elim (no_prime_in_gap (start:=3210930) (ds:=[2,821,2,3,2,5,2,163,2,3,2,127,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210947 : List Entry := [⟨2,17,2,10310180635213⟩,⟨3,5,3,10310180636803⟩,⟨11,3,8,10310180636377⟩,⟨27,14,9,10310180635303⟩,⟨2,23,11,10310180600233⟩,⟨3,6,5,10310180636779⟩,⟨11,12,10,10310180633651⟩,⟨27,24,4,10310180590459⟩]
private theorem at3210947 : Packed 3210947 :=
  packed_of_table table3210947 (by decide +kernel) ⟨p10310180635213,p10310180636803,p10310180636377,p10310180635303,p10310180600233,p10310180636779,p10310180633651,p10310180590459,True.intro⟩ (by decide +kernel)

theorem span3210947 {m : ℕ} (lo : 3210947 ≤ m) (hi : m < 3210953) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210947
  · simpa only [same] using at3210947
  · exact False.elim (no_prime_in_gap (start:=3210948) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3210953 : List Entry := [⟨2,10,7,10310219167987⟩,⟨3,3,4,10310219168201⟩,⟨11,15,8,10310219167169⟩,⟨27,5,6,10310219168167⟩,⟨2,7,11,10310219160277⟩,⟨3,13,9,10310219166823⟩,⟨11,17,3,10310219166619⟩,⟨27,18,10,10310219162627⟩]
private theorem at3210953 : Packed 3210953 :=
  packed_of_table table3210953 (by decide +kernel) ⟨p10310219167987,p10310219168201,p10310219167169,p10310219168167,p10310219160277,p10310219166823,p10310219166619,p10310219162627,True.intro⟩ (by decide +kernel)

theorem span3210953 {m : ℕ} (lo : 3210953 ≤ m) (hi : m < 3210959) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210953
  · simpa only [same] using at3210953
  · exact False.elim (no_prime_in_gap (start:=3210954) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
