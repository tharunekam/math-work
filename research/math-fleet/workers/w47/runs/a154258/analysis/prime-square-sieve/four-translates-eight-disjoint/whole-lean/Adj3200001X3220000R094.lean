import AdjacentEightKernel
import Adj3200001X3220000P282
import Adj3200001X3220000P283

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3213851 : List Entry := [⟨2,2,7,10328838250033⟩,⟨3,11,3,10328838250111⟩,⟨11,9,5,10328838250153⟩,⟨27,13,6,10328838249931⟩,⟨2,22,4,10328838232483⟩,⟨3,19,9,10328838244867⟩,⟨11,15,2,10328838249601⟩,⟨27,12,8,10328838249643⟩]
private theorem at3213851 : Packed 3213851 :=
  packed_of_table table3213851 (by decide +kernel) ⟨p10328838250033,p10328838250111,p10328838250153,p10328838249931,p10328838232483,p10328838244867,p10328838249601,p10328838249643,True.intro⟩ (by decide +kernel)

theorem span3213851 {m : ℕ} (lo : 3213851 ≤ m) (hi : m < 3213853) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213851
  · simpa only [same] using at3213851
  · exact False.elim (no_prime_in_gap (start:=3213852) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3213853 : List Entry := [⟨2,5,4,10328851105597⟩,⟨3,6,5,10328851105579⟩,⟨11,4,6,10328851105553⟩,⟨27,18,10,10328851100027⟩,⟨2,8,7,10328851105421⟩,⟨3,11,9,10328851104367⟩,⟨11,16,3,10328851104629⟩,⟨27,21,2,10328851094689⟩]
private theorem at3213853 : Packed 3213853 :=
  packed_of_table table3213853 (by decide +kernel) ⟨p10328851105597,p10328851105579,p10328851105553,p10328851100027,p10328851105421,p10328851104367,p10328851104629,p10328851094689,True.intro⟩ (by decide +kernel)

theorem span3213853 {m : ℕ} (lo : 3213853 ≤ m) (hi : m < 3213877) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213853
  · simpa only [same] using at3213853
  · exact False.elim (no_prime_in_gap (start:=3213854) (ds:=[2,3,2,37,2,11,2,3,2,31,2,5,2,3,2,19,2,163,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3213877 : List Entry := [⟨2,10,5,10329005371051⟩,⟨3,12,8,10329005370547⟩,⟨11,15,7,10329005370361⟩,⟨27,21,2,10329005360209⟩,⟨2,7,10,10329005368093⟩,⟨3,13,9,10329005369743⟩,⟨11,17,6,10329005369479⟩,⟨27,8,12,10329005350399⟩]
private theorem at3213877 : Packed 3213877 :=
  packed_of_table table3213877 (by decide +kernel) ⟨p10329005371051,p10329005370547,p10329005370361,p10329005360209,p10329005368093,p10329005369743,p10329005369479,p10329005350399,True.intro⟩ (by decide +kernel)

theorem span3213877 {m : ℕ} (lo : 3213877 ≤ m) (hi : m < 3213887) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213877
  · simpa only [same] using at3213877
  · exact False.elim (no_prime_in_gap (start:=3213878) (ds:=[2,3,2,11,2,137,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213887 : List Entry := [⟨2,7,7,10329069648589⟩,⟨3,6,5,10329069648739⟩,⟨11,10,9,10329069647569⟩,⟨27,22,6,10329069631021⟩,⟨2,2,8,10329069648329⟩,⟨3,18,2,10329069646187⟩,⟨11,25,3,10329069573751⟩,⟨27,21,11,10329069629929⟩]
private theorem at3213887 : Packed 3213887 :=
  packed_of_table table3213887 (by decide +kernel) ⟨p10329069648589,p10329069648739,p10329069647569,p10329069631021,p10329069648329,p10329069646187,p10329069573751,p10329069629929,True.intro⟩ (by decide +kernel)

theorem span3213887 {m : ℕ} (lo : 3213887 ≤ m) (hi : m < 3213893) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213887
  · simpa only [same] using at3213887
  · exact False.elim (no_prime_in_gap (start:=3213888) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3213893 : List Entry := [⟨2,10,7,10329108215227⟩,⟨3,6,10,10329108212419⟩,⟨11,16,9,10329108213317⟩,⟨27,9,11,10329108207521⟩,⟨2,2,13,10329108161161⟩,⟨3,21,4,10329108204497⟩,⟨11,20,3,10329108208691⟩,⟨27,8,12,10329108194719⟩]
private theorem at3213893 : Packed 3213893 :=
  packed_of_table table3213893 (by decide +kernel) ⟨p10329108215227,p10329108212419,p10329108213317,p10329108207521,p10329108161161,p10329108204497,p10329108208691,p10329108194719,True.intro⟩ (by decide +kernel)

theorem span3213893 {m : ℕ} (lo : 3213893 ≤ m) (hi : m < 3213937) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213893
  · simpa only [same] using at3213893
  · exact False.elim (no_prime_in_gap (start:=3213894) (ds:=[2,5,2,3,2,13,2,17,2,3,2,5,2,19,2,3,2,739,2,1307,2,3,2,7,2,439,2,3,2,67,2,5,2,3,2,1409,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3213937 : List Entry := [⟨2,2,13,10329390985681⟩,⟨3,5,3,10329391039963⟩,⟨11,6,8,10329391039531⟩,⟨27,18,2,10329391037411⟩,⟨2,26,4,10329390918569⟩,⟨3,15,5,10329391039337⟩,⟨11,16,6,10329391038929⟩,⟨27,3,11,10329391032073⟩]
private theorem at3213937 : Packed 3213937 :=
  packed_of_table table3213937 (by decide +kernel) ⟨p10329390985681,p10329391039963,p10329391039531,p10329391037411,p10329390918569,p10329391039337,p10329391038929,p10329391032073,True.intro⟩ (by decide +kernel)

theorem span3213937 {m : ℕ} (lo : 3213937 ≤ m) (hi : m < 3213961) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213937
  · simpa only [same] using at3213937
  · exact False.elim (no_prime_in_gap (start:=3213938) (ds:=[2,3,2,349,2,659,2,3,2,11,2,41,2,3,2,617,2,5,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3213961 : List Entry := [⟨2,2,5,10329545309497⟩,⟨3,3,8,10329545309081⟩,⟨11,16,3,10329545308541⟩,⟨27,15,10,10329545305913⟩,⟨2,8,7,10329545309333⟩,⟨3,18,13,10329545252651⟩,⟨11,17,9,10329545306779⟩,⟨27,21,2,10329545298601⟩]
private theorem at3213961 : Packed 3213961 :=
  packed_of_table table3213961 (by decide +kernel) ⟨p10329545309497,p10329545309081,p10329545308541,p10329545305913,p10329545309333,p10329545252651,p10329545306779,p10329545298601,True.intro⟩ (by decide +kernel)

theorem span3213961 {m : ℕ} (lo : 3213961 ≤ m) (hi : m < 3213979) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213961
  · simpa only [same] using at3213961
  · exact False.elim (no_prime_in_gap (start:=3213962) (ds:=[2,3,2,5,2,431,2,3,2,73,2,7,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3213979 : List Entry := [⟨2,4,7,10329661012271⟩,⟨3,15,10,10329661008809⟩,⟨11,18,8,10329661009427⟩,⟨27,5,6,10329661012399⟩,⟨2,13,4,10329661012201⟩,⟨3,8,12,10329660991687⟩,⟨11,12,11,10329661004387⟩,⟨27,2,9,10329661011311⟩]
private theorem at3213979 : Packed 3213979 :=
  packed_of_table table3213979 (by decide +kernel) ⟨p10329661012271,p10329661008809,p10329661009427,p10329661012399,p10329661012201,p10329660991687,p10329661004387,p10329661011311,True.intro⟩ (by decide +kernel)

theorem span3213979 {m : ℕ} (lo : 3213979 ≤ m) (hi : m < 3214007) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3213979
  · simpa only [same] using at3213979
  · exact False.elim (no_prime_in_gap (start:=3213980) (ds:=[2,3,2,19,2,5,2,3,2,127,2,11,2,3,2,5,2,23,2,3,2,7,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214007 : List Entry := [⟨2,7,4,10329840996029⟩,⟨3,9,7,10329840995849⟩,⟨11,10,9,10329840994849⟩,⟨27,11,6,10329840995923⟩,⟨2,17,8,10329840994013⟩,⟨3,15,5,10329840995417⟩,⟨11,2,12,10329840975323⟩,⟨27,13,3,10329840995839⟩]
private theorem at3214007 : Packed 3214007 :=
  packed_of_table table3214007 (by decide +kernel) ⟨p10329840996029,p10329840995849,p10329840994849,p10329840995923,p10329840994013,p10329840995417,p10329840975323,p10329840995839,True.intro⟩ (by decide +kernel)

theorem span3214007 {m : ℕ} (lo : 3214007 ≤ m) (hi : m < 3214019) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214007
  · simpa only [same] using at3214007
  · exact False.elim (no_prime_in_gap (start:=3214008) (ds:=[2,83,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214019 : List Entry := [⟨2,17,4,10329918130757⟩,⟨3,12,8,10329918131779⟩,⟨11,2,6,10329918132307⟩,⟨27,14,3,10329918132007⟩,⟨2,20,5,10329918125573⟩,⟨3,3,11,10329918124441⟩,⟨11,9,7,10329918132169⟩,⟨27,7,9,10329918131219⟩]
private theorem at3214019 : Packed 3214019 :=
  packed_of_table table3214019 (by decide +kernel) ⟨p10329918130757,p10329918131779,p10329918132307,p10329918132007,p10329918125573,p10329918124441,p10329918132169,p10329918131219,True.intro⟩ (by decide +kernel)

theorem span3214019 {m : ℕ} (lo : 3214019 ≤ m) (hi : m < 3214027) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214019
  · simpa only [same] using at3214019
  · exact False.elim (no_prime_in_gap (start:=3214020) (ds:=[2,19,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
