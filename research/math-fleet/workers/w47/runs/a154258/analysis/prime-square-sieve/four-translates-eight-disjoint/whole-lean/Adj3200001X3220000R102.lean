import AdjacentEightKernel
import Adj3200001X3220000P289
import Adj3200001X3220000P290

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3214903 : List Entry := [⟨2,17,10,10335601294789⟩,⟨3,15,5,10335601298777⟩,⟨11,9,7,10335601299217⟩,⟨27,11,3,10335601299343⟩,⟨2,2,11,10335601291489⟩,⟨3,5,9,10335601298251⟩,⟨11,16,6,10335601298369⟩,⟨27,6,8,10335601298987⟩]
private theorem at3214903 : Packed 3214903 :=
  packed_of_table table3214903 (by decide +kernel) ⟨p10335601294789,p10335601298777,p10335601299217,p10335601299343,p10335601291489,p10335601298251,p10335601298369,p10335601298987,True.intro⟩ (by decide +kernel)

theorem span3214903 {m : ℕ} (lo : 3214903 ≤ m) (hi : m < 3214909) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214903
  · simpa only [same] using at3214903
  · exact False.elim (no_prime_in_gap (start:=3214904) (ds:=[2,3,2,773,2]) (by decide +kernel) (by omega) hi prime)

private def table3214909 : List Entry := [⟨2,14,4,10335639877897⟩,⟨3,2,9,10335639877127⟩,⟨11,15,2,10335639877681⟩,⟨27,7,6,10335639878231⟩,⟨2,11,8,10335639877753⟩,⟨3,3,10,10335639875257⟩,⟨11,16,3,10335639877301⟩,⟨27,18,5,10335639875699⟩]
private theorem at3214909 : Packed 3214909 :=
  packed_of_table table3214909 (by decide +kernel) ⟨p10335639877897,p10335639877127,p10335639877681,p10335639878231,p10335639877753,p10335639875257,p10335639877301,p10335639875699,True.intro⟩ (by decide +kernel)

theorem span3214909 {m : ℕ} (lo : 3214909 ≤ m) (hi : m < 3214949) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214909
  · simpa only [same] using at3214909
  · exact False.elim (no_prime_in_gap (start:=3214910) (ds:=[2,3,2,13,2,5,2,3,2,911,2,17,2,3,2,5,2,53,2,3,2,101,2,19,2,3,2,11,2,7,2,3,2,647,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214949 : List Entry := [⟨2,7,4,10335897072581⟩,⟨3,2,6,10335897072539⟩,⟨11,12,2,10335897072467⟩,⟨27,14,3,10335897072247⟩,⟨2,10,10,10335897069523⟩,⟨3,11,9,10335897071359⟩,⟨11,3,8,10335897072169⟩,⟨27,15,7,10335897071849⟩]
private theorem at3214949 : Packed 3214949 :=
  packed_of_table table3214949 (by decide +kernel) ⟨p10335897072581,p10335897072539,p10335897072467,p10335897072247,p10335897069523,p10335897071359,p10335897072169,p10335897071849,True.intro⟩ (by decide +kernel)

theorem span3214949 {m : ℕ} (lo : 3214949 ≤ m) (hi : m < 3214997) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214949
  · simpa only [same] using at3214949
  · exact False.elim (no_prime_in_gap (start:=3214950) (ds:=[2,71,2,3,2,5,2,853,2,3,2,743,2,23,2,3,2,7,2,29,2,3,2,149,2,5,2,3,2,31,2,7,2,3,2,5,2,419,2,3,2,13,2,73,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214997 : List Entry := [⟨2,4,2,10336205710007⟩,⟨3,9,5,10336205709953⟩,⟨11,10,3,10336205709961⟩,⟨27,2,6,10336205709971⟩,⟨2,11,4,10336205709913⟩,⟨3,3,8,10336205709569⟩,⟨11,15,7,10336205709241⟩,⟨27,18,10,10336205704427⟩]
private theorem at3214997 : Packed 3214997 :=
  packed_of_table table3214997 (by decide +kernel) ⟨p10336205710007,p10336205709953,p10336205709961,p10336205709971,p10336205709913,p10336205709569,p10336205709241,p10336205704427,True.intro⟩ (by decide +kernel)

theorem span3214997 {m : ℕ} (lo : 3214997 ≤ m) (hi : m < 3215011) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214997
  · simpa only [same] using at3214997
  · exact False.elim (no_prime_in_gap (start:=3214998) (ds:=[2,587,2,3,2,11,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3215011 : List Entry := [⟨2,4,7,10336295729951⟩,⟨3,7,3,10336295730107⟩,⟨11,3,8,10336295729689⟩,⟨27,10,6,10336295730029⟩,⟨2,20,2,10336295723357⟩,⟨3,12,4,10336295729971⟩,⟨11,9,11,10336295722177⟩,⟨27,11,9,10336295728903⟩]
private theorem at3215011 : Packed 3215011 :=
  packed_of_table table3215011 (by decide +kernel) ⟨p10336295729951,p10336295730107,p10336295729689,p10336295730029,p10336295723357,p10336295729971,p10336295722177,p10336295728903,True.intro⟩ (by decide +kernel)

theorem span3215011 {m : ℕ} (lo : 3215011 ≤ m) (hi : m < 3215021) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215011
  · simpa only [same] using at3215011
  · exact False.elim (no_prime_in_gap (start:=3215012) (ds:=[2,3,2,5,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215021 : List Entry := [⟨2,10,4,10336360030379⟩,⟨3,2,9,10336360029287⟩,⟨11,9,8,10336360029977⟩,⟨27,15,2,10336360029857⟩,⟨2,8,7,10336360030253⟩,⟨3,19,6,10336360026199⟩,⟨11,18,5,10336360027843⟩,⟨27,5,12,10336360009727⟩]
private theorem at3215021 : Packed 3215021 :=
  packed_of_table table3215021 (by decide +kernel) ⟨p10336360030379,p10336360029287,p10336360029977,p10336360029857,p10336360030253,p10336360026199,p10336360027843,p10336360009727,True.intro⟩ (by decide +kernel)

theorem span3215021 {m : ℕ} (lo : 3215021 ≤ m) (hi : m < 3215039) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215021
  · simpa only [same] using at3215021
  · exact False.elim (no_prime_in_gap (start:=3215022) (ds:=[2,7,2,3,2,29,2,107,2,3,2,53,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215039 : List Entry := [⟨2,5,4,10336475771509⟩,⟨3,7,3,10336475771507⟩,⟨11,12,2,10336475771387⟩,⟨27,18,5,10336475768939⟩,⟨2,16,7,10336475770367⟩,⟨3,6,10,10336475768491⟩,⟨11,20,9,10336475763611⟩,⟨27,8,12,10336475750791⟩]
private theorem at3215039 : Packed 3215039 :=
  packed_of_table table3215039 (by decide +kernel) ⟨p10336475771509,p10336475771507,p10336475771387,p10336475768939,p10336475770367,p10336475768491,p10336475763611,p10336475750791,True.intro⟩ (by decide +kernel)

theorem span3215039 {m : ℕ} (lo : 3215039 ≤ m) (hi : m < 3215071) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215039
  · simpa only [same] using at3215039
  · exact False.elim (no_prime_in_gap (start:=3215040) (ds:=[2,31,2,3,2,5,2,11,2,3,2,7,2,1523,2,3,2,17,2,251,2,3,2,79,2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3215071 : List Entry := [⟨2,10,4,10336681534979⟩,⟨3,13,6,10336681534747⟩,⟨11,15,8,10336681534001⟩,⟨27,3,10,10336681532041⟩,⟨2,4,7,10336681534871⟩,⟨3,18,2,10336681532459⟩,⟨11,16,9,10336681532909⟩,⟨27,26,3,10336681413671⟩]
private theorem at3215071 : Packed 3215071 :=
  packed_of_table table3215071 (by decide +kernel) ⟨p10336681534979,p10336681534747,p10336681534001,p10336681532041,p10336681534871,p10336681532459,p10336681532909,p10336681413671,True.intro⟩ (by decide +kernel)

theorem span3215071 {m : ℕ} (lo : 3215071 ≤ m) (hi : m < 3215081) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215071
  · simpa only [same] using at3215071
  · exact False.elim (no_prime_in_gap (start:=3215072) (ds:=[2,3,2,5,2,1201,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3215081 : List Entry := [⟨2,7,4,10336745836541⟩,⟨3,12,8,10336745835979⟩,⟨11,15,2,10336745835961⟩,⟨27,2,6,10336745836523⟩,⟨2,10,10,10336745833483⟩,⟨3,11,9,10336745835319⟩,⟨11,20,3,10336745829803⟩,⟨27,6,11,10336745828659⟩]
private theorem at3215081 : Packed 3215081 :=
  packed_of_table table3215081 (by decide +kernel) ⟨p10336745836541,p10336745835979,p10336745835961,p10336745836523,p10336745833483,p10336745835319,p10336745829803,p10336745828659,True.intro⟩ (by decide +kernel)

theorem span3215081 {m : ℕ} (lo : 3215081 ≤ m) (hi : m < 3215083) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215081
  · simpa only [same] using at3215081
  · exact False.elim (no_prime_in_gap (start:=3215082) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3215083 : List Entry := [⟨2,10,5,10336758696811⟩,⟨3,12,8,10336758696307⟩,⟨11,9,7,10336758696697⟩,⟨27,15,10,10336758693281⟩,⟨2,11,4,10336758696793⟩,⟨3,16,12,10336758675169⟩,⟨11,2,9,10336758695743⟩,⟨27,22,3,10336758679201⟩]
private theorem at3215083 : Packed 3215083 :=
  packed_of_table table3215083 (by decide +kernel) ⟨p10336758696811,p10336758696307,p10336758696697,p10336758693281,p10336758696793,p10336758675169,p10336758695743,p10336758679201,True.intro⟩ (by decide +kernel)

theorem span3215083 {m : ℕ} (lo : 3215083 ≤ m) (hi : m < 3215099) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3215083
  · simpa only [same] using at3215083
  · exact False.elim (no_prime_in_gap (start:=3215084) (ds:=[2,3,2,59,2,293,2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
