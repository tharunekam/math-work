import AdjacentEightKernel
import Adj3200001X3220000P238
import Adj3200001X3220000P239

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3206009 : List Entry := [⟨2,2,5,10278493708057⟩,⟨3,6,7,10278493707907⟩,⟨11,21,4,10278493697137⟩,⟨27,12,8,10278493707523⟩,⟨2,16,10,10278493704071⟩,⟨3,9,11,10278493700129⟩,⟨11,26,9,10278493585543⟩,⟨27,18,2,10278493705523⟩]
private theorem at3206009 : Packed 3206009 :=
  packed_of_table table3206009 (by decide +kernel) ⟨p10278493708057,p10278493707907,p10278493697137,p10278493707523,p10278493704071,p10278493700129,p10278493585543,p10278493705523,True.intro⟩ (by decide +kernel)

theorem span3206009 {m : ℕ} (lo : 3206009 ≤ m) (hi : m < 3206029) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206009
  · simpa only [same] using at3206009
  · exact False.elim (no_prime_in_gap (start:=3206010) (ds:=[2,47,2,3,2,5,2,67,2,3,2,7,2,53,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3206029 : List Entry := [⟨2,4,2,10278621948839⟩,⟨3,6,4,10278621948827⟩,⟨11,8,6,10278621948767⟩,⟨27,13,3,10278621948631⟩,⟨2,22,8,10278621930691⟩,⟨3,19,9,10278621943507⟩,⟨11,5,12,10278621928111⟩,⟨27,9,11,10278621940913⟩]
private theorem at3206029 : Packed 3206029 :=
  packed_of_table table3206029 (by decide +kernel) ⟨p10278621948839,p10278621948827,p10278621948767,p10278621948631,p10278621930691,p10278621943507,p10278621928111,p10278621940913,True.intro⟩ (by decide +kernel)

theorem span3206029 {m : ℕ} (lo : 3206029 ≤ m) (hi : m < 3206083) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206029
  · simpa only [same] using at3206029
  · exact False.elim (no_prime_in_gap (start:=3206030) (ds:=[2,3,2,149,2,5,2,3,2,23,2,19,2,3,2,5,2,13,2,3,2,31,2,181,2,3,2,79,2,313,2,3,2,7,2,5,2,3,2,179,2,11,2,3,2,5,2,7,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3206083 : List Entry := [⟨2,4,5,10278968202863⟩,⟨3,5,3,10278968202883⟩,⟨11,2,9,10278968201743⟩,⟨27,6,8,10278968202467⟩,⟨2,7,7,10278968202709⟩,⟨3,11,6,10278968202739⟩,⟨11,14,12,10278968181787⟩,⟨27,9,11,10278968194961⟩]
private theorem at3206083 : Packed 3206083 :=
  packed_of_table table3206083 (by decide +kernel) ⟨p10278968202863,p10278968202883,p10278968201743,p10278968202467,p10278968202709,p10278968202739,p10278968181787,p10278968194961,True.intro⟩ (by decide +kernel)

theorem span3206083 {m : ℕ} (lo : 3206083 ≤ m) (hi : m < 3206101) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206083
  · simpa only [same] using at3206083
  · exact False.elim (no_prime_in_gap (start:=3206084) (ds:=[2,3,2,37,2,199,2,3,2,11,2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3206101 : List Entry := [⟨2,5,4,10279083622189⟩,⟨3,11,3,10279083622111⟩,⟨11,9,2,10279083622177⟩,⟨27,15,5,10279083621593⟩,⟨2,2,7,10279083622033⟩,⟨3,14,9,10279083620671⟩,⟨11,3,8,10279083621769⟩,⟨27,17,6,10279083620567⟩]
private theorem at3206101 : Packed 3206101 :=
  packed_of_table table3206101 (by decide +kernel) ⟨p10279083622189,p10279083622111,p10279083622177,p10279083621593,p10279083622033,p10279083620671,p10279083621769,p10279083620567,True.intro⟩ (by decide +kernel)

theorem span3206101 {m : ℕ} (lo : 3206101 ≤ m) (hi : m < 3206143) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206101
  · simpa only [same] using at3206101
  · exact False.elim (no_prime_in_gap (start:=3206102) (ds:=[2,3,2,5,2,283,2,3,2,631,2,31,2,3,2,19,2,7,2,3,2,43,2,5,2,3,2,53,2,23,2,3,2,5,2,11,2,3,2,97,2]) (by decide +kernel) (by omega) hi prime)

private def table3206143 : List Entry := [⟨2,17,2,10279352934853⟩,⟨3,19,6,10279352932207⟩,⟨11,10,3,10279352936401⟩,⟨27,3,8,10279352936033⟩,⟨2,4,11,10279352928527⟩,⟨3,21,7,10279352925337⟩,⟨11,9,10,10279352933401⟩,⟨27,7,9,10279352935307⟩]
private theorem at3206143 : Packed 3206143 :=
  packed_of_table table3206143 (by decide +kernel) ⟨p10279352934853,p10279352932207,p10279352936401,p10279352936033,p10279352928527,p10279352925337,p10279352933401,p10279352935307,True.intro⟩ (by decide +kernel)

theorem span3206143 {m : ℕ} (lo : 3206143 ≤ m) (hi : m < 3206167) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206143
  · simpa only [same] using at3206143
  · exact False.elim (no_prime_in_gap (start:=3206144) (ds:=[2,3,2,7,2,17,2,3,2,29,2,5,2,3,2,11,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3206167 : List Entry := [⟨2,5,4,10279506831877⟩,⟨3,6,2,10279506831883⟩,⟨11,17,9,10279506829147⟩,⟨27,9,5,10279506831857⟩,⟨2,2,7,10279506831721⟩,⟨3,11,6,10279506831739⟩,⟨11,10,12,10279506811109⟩,⟨27,3,10,10279506828889⟩]
private theorem at3206167 : Packed 3206167 :=
  packed_of_table table3206167 (by decide +kernel) ⟨p10279506831877,p10279506831883,p10279506829147,p10279506831857,p10279506831721,p10279506831739,p10279506811109,p10279506828889,True.intro⟩ (by decide +kernel)

theorem span3206167 {m : ℕ} (lo : 3206167 ≤ m) (hi : m < 3206171) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206167
  · simpa only [same] using at3206167
  · exact False.elim (no_prime_in_gap (start:=3206168) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206171 : List Entry := [⟨2,23,7,10279532452417⟩,⟨3,6,4,10279532481227⟩,⟨11,3,8,10279532480809⟩,⟨27,7,9,10279532480099⟩,⟨2,4,13,10279532426951⟩,⟨3,18,2,10279532478659⟩,⟨11,16,6,10279532480201⟩,⟨27,9,10,10279532478209⟩]
private theorem at3206171 : Packed 3206171 :=
  packed_of_table table3206171 (by decide +kernel) ⟨p10279532452417,p10279532481227,p10279532480809,p10279532480099,p10279532426951,p10279532478659,p10279532480201,p10279532478209,True.intro⟩ (by decide +kernel)

theorem span3206171 {m : ℕ} (lo : 3206171 ≤ m) (hi : m < 3206179) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206171
  · simpa only [same] using at3206171
  · exact False.elim (no_prime_in_gap (start:=3206172) (ds:=[2,883,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3206179 : List Entry := [⟨2,2,4,10279583780033⟩,⟨3,14,6,10279583779603⟩,⟨11,15,10,10279583776417⟩,⟨27,12,8,10279583779483⟩,⟨2,20,5,10279583773253⟩,⟨3,21,2,10279583769097⟩,⟨11,7,12,10279583759303⟩,⟨27,19,3,10279583775883⟩]
private theorem at3206179 : Packed 3206179 :=
  packed_of_table table3206179 (by decide +kernel) ⟨p10279583780033,p10279583779603,p10279583776417,p10279583779483,p10279583773253,p10279583769097,p10279583759303,p10279583775883,True.intro⟩ (by decide +kernel)

theorem span3206179 {m : ℕ} (lo : 3206179 ≤ m) (hi : m < 3206197) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206179
  · simpa only [same] using at3206179
  · exact False.elim (no_prime_in_gap (start:=3206180) (ds:=[2,3,2,17,2,5,2,3,2,7,2,509,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3206197 : List Entry := [⟨2,8,7,10279699202621⟩,⟨3,9,5,10279699202753⟩,⟨11,16,9,10279699200677⟩,⟨27,5,6,10279699202767⟩,⟨2,2,8,10279699202369⟩,⟨3,12,4,10279699202659⟩,⟨11,23,3,10279699174159⟩,⟨27,15,10,10279699199201⟩]
private theorem at3206197 : Packed 3206197 :=
  packed_of_table table3206197 (by decide +kernel) ⟨p10279699202621,p10279699202753,p10279699200677,p10279699202767,p10279699202369,p10279699202659,p10279699174159,p10279699199201,True.intro⟩ (by decide +kernel)

theorem span3206197 {m : ℕ} (lo : 3206197 ≤ m) (hi : m < 3206213) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206197
  · simpa only [same] using at3206197
  · exact False.elim (no_prime_in_gap (start:=3206198) (ds:=[2,3,2,271,2,7,2,3,2,83,2,43,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206213 : List Entry := [⟨2,7,10,10279801798333⟩,⟨3,11,3,10279801801279⟩,⟨11,15,7,10279801800601⟩,⟨27,13,9,10279801800007⟩,⟨2,10,16,10279800827147⟩,⟨3,27,11,10279801597033⟩,⟨11,19,12,10279801776463⟩,⟨27,18,2,10279801798811⟩]
private theorem at3206213 : Packed 3206213 :=
  packed_of_table table3206213 (by decide +kernel) ⟨p10279801798333,p10279801801279,p10279801800601,p10279801800007,p10279800827147,p10279801597033,p10279801776463,p10279801798811,True.intro⟩ (by decide +kernel)

theorem span3206213 {m : ℕ} (lo : 3206213 ≤ m) (hi : m < 3206219) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206213
  · simpa only [same] using at3206213
  · exact False.elim (no_prime_in_gap (start:=3206214) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
