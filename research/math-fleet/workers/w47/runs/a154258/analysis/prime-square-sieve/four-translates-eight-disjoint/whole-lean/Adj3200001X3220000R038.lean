import AdjacentEightKernel
import Adj3200001X3220000P235
import Adj3200001X3220000P236

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3205523 : List Entry := [⟨2,4,2,10275377703527⟩,⟨3,6,5,10275377703499⟩,⟨11,7,6,10275377703463⟩,⟨27,13,3,10275377703319⟩,⟨2,2,7,10275377703361⟩,⟨3,12,4,10275377703379⟩,⟨11,18,10,10275377697931⟩,⟨27,14,12,10275377682443⟩]
private theorem at3205523 : Packed 3205523 :=
  packed_of_table table3205523 (by decide +kernel) ⟨p10275377703527,p10275377703499,p10275377703463,p10275377703319,p10275377703361,p10275377703379,p10275377697931,p10275377682443,True.intro⟩ (by decide +kernel)

theorem span3205523 {m : ℕ} (lo : 3205523 ≤ m) (hi : m < 3205589) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205523
  · simpa only [same] using at3205523
  · exact False.elim (no_prime_in_gap (start:=3205524) (ds:=[2,5,2,3,2,59,2,7,2,3,2,5,2,17,2,3,2,47,2,11,2,3,2,19,2,691,2,3,2,13,2,5,2,3,2,7,2,257,2,3,2,5,2,607,2,3,2,17,2,7,2,3,2,653,2,13,2,3,2,79,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205589 : List Entry := [⟨2,7,2,10275800836909⟩,⟨3,13,3,10275800836687⟩,⟨11,12,7,10275800836619⟩,⟨27,5,6,10275800836879⟩,⟨2,8,5,10275800836877⟩,⟨3,3,8,10275800836481⟩,⟨11,10,9,10275800835721⟩,⟨27,18,10,10275800831339⟩]
private theorem at3205589 : Packed 3205589 :=
  packed_of_table table3205589 (by decide +kernel) ⟨p10275800836909,p10275800836687,p10275800836619,p10275800836879,p10275800836877,p10275800836481,p10275800835721,p10275800831339,True.intro⟩ (by decide +kernel)

theorem span3205589 {m : ℕ} (lo : 3205589 ≤ m) (hi : m < 3205597) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205589
  · simpa only [same] using at3205589
  · exact False.elim (no_prime_in_gap (start:=3205590) (ds:=[2,1193,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3205597 : List Entry := [⟨2,26,2,10275852005017⟩,⟨3,5,3,10275852126403⟩,⟨11,3,8,10275852125977⟩,⟨27,9,5,10275852126377⟩,⟨2,2,16,10275851152241⟩,⟨3,15,7,10275852125633⟩,⟨11,18,10,10275852120811⟩,⟨27,17,9,10275852123683⟩]
private theorem at3205597 : Packed 3205597 :=
  packed_of_table table3205597 (by decide +kernel) ⟨p10275852005017,p10275852126403,p10275852125977,p10275852126377,p10275851152241,p10275852125633,p10275852120811,p10275852123683,True.intro⟩ (by decide +kernel)

theorem span3205597 {m : ℕ} (lo : 3205597 ≤ m) (hi : m < 3205603) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205597
  · simpa only [same] using at3205597
  · exact False.elim (no_prime_in_gap (start:=3205598) (ds:=[2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3205603 : List Entry := [⟨2,4,5,10275890593583⟩,⟨3,5,6,10275890593543⟩,⟨11,9,7,10275890593417⟩,⟨27,11,9,10275890592391⟩,⟨2,13,8,10275890592937⟩,⟨3,19,3,10275890589427⟩,⟨11,12,10,10275890590451⟩,⟨27,21,2,10275890582689⟩]
private theorem at3205603 : Packed 3205603 :=
  packed_of_table table3205603 (by decide +kernel) ⟨p10275890593583,p10275890593543,p10275890593417,p10275890592391,p10275890592937,p10275890589427,p10275890590451,p10275890582689,True.intro⟩ (by decide +kernel)

theorem span3205603 {m : ℕ} (lo : 3205603 ≤ m) (hi : m < 3205627) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205603
  · simpa only [same] using at3205603
  · exact False.elim (no_prime_in_gap (start:=3205604) (ds:=[2,3,2,43,2,11,2,3,2,107,2,5,2,3,2,503,2,1433,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3205627 : List Entry := [⟨2,10,7,10276044462907⟩,⟨3,2,6,10276044463067⟩,⟨11,9,5,10276044463081⟩,⟨27,15,10,10276044459521⟩,⟨2,17,2,10276044461533⟩,⟨3,6,8,10276044462683⟩,⟨11,4,9,10276044461981⟩,⟨27,8,12,10276044442399⟩]
private theorem at3205627 : Packed 3205627 :=
  packed_of_table table3205627 (by decide +kernel) ⟨p10276044462907,p10276044463067,p10276044463081,p10276044459521,p10276044461533,p10276044462683,p10276044461981,p10276044442399,True.intro⟩ (by decide +kernel)

theorem span3205627 {m : ℕ} (lo : 3205627 ≤ m) (hi : m < 3205637) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205627
  · simpa only [same] using at3205627
  · exact False.elim (no_prime_in_gap (start:=3205628) (ds:=[2,3,2,11,2,1697,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205637 : List Entry := [⟨2,4,5,10276108575743⟩,⟨3,10,6,10276108575653⟩,⟨11,6,8,10276108575331⟩,⟨27,18,7,10276108573043⟩,⟨2,16,10,10276108571759⟩,⟨3,12,4,10276108575619⟩,⟨11,15,2,10276108575169⟩,⟨27,19,9,10276108570459⟩]
private theorem at3205637 : Packed 3205637 :=
  packed_of_table table3205637 (by decide +kernel) ⟨p10276108575743,p10276108575653,p10276108575331,p10276108573043,p10276108571759,p10276108575619,p10276108575169,p10276108570459,True.intro⟩ (by decide +kernel)

theorem span3205637 {m : ℕ} (lo : 3205637 ≤ m) (hi : m < 3205651) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205637
  · simpa only [same] using at3205637
  · exact False.elim (no_prime_in_gap (start:=3205638) (ds:=[2,17,2,3,2,7,2,5,2,3,2,73,2]) (by decide +kernel) (by omega) hi prime)

private def table3205651 : List Entry := [⟨2,5,4,10276198333789⟩,⟨3,14,9,10276198332271⟩,⟨11,10,6,10276198333693⟩,⟨27,21,2,10276198322881⟩,⟨2,2,11,10276198325881⟩,⟨3,17,3,10276198332203⟩,⟨11,24,5,10276198287419⟩,⟨27,8,12,10276198313071⟩]
private theorem at3205651 : Packed 3205651 :=
  packed_of_table table3205651 (by decide +kernel) ⟨p10276198333789,p10276198332271,p10276198333693,p10276198322881,p10276198325881,p10276198332203,p10276198287419,p10276198313071,True.intro⟩ (by decide +kernel)

theorem span3205651 {m : ℕ} (lo : 3205651 ≤ m) (hi : m < 3205681) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205651
  · simpa only [same] using at3205651
  · exact False.elim (no_prime_in_gap (start:=3205652) (ds:=[2,3,2,5,2,7,2,3,2,19,2,137,2,3,2,41,2,103,2,3,2,17,2,5,2,3,2,31,2]) (by decide +kernel) (by omega) hi prime)

private def table3205681 : List Entry := [⟨2,8,7,10276390673573⟩,⟨3,14,3,10276390673383⟩,⟨11,15,10,10276390670137⟩,⟨27,13,6,10276390673491⟩,⟨2,17,4,10276390672157⟩,⟨3,12,8,10276390673179⟩,⟨11,24,5,10276390627379⟩,⟨27,2,9,10276390672631⟩]
private theorem at3205681 : Packed 3205681 :=
  packed_of_table table3205681 (by decide +kernel) ⟨p10276390673573,p10276390673383,p10276390670137,p10276390673491,p10276390672157,p10276390673179,p10276390627379,p10276390672631,True.intro⟩ (by decide +kernel)

theorem span3205681 {m : ℕ} (lo : 3205681 ≤ m) (hi : m < 3205687) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205681
  · simpa only [same] using at3205681
  · exact False.elim (no_prime_in_gap (start:=3205682) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3205687 : List Entry := [⟨2,11,4,10276429141873⟩,⟨3,12,8,10276429141387⟩,⟨11,9,7,10276429141777⟩,⟨27,15,5,10276429141361⟩,⟨2,16,10,10276429137959⟩,⟨3,6,11,10276429134043⟩,⟨11,19,12,10276429117063⟩,⟨27,18,13,10276429085123⟩]
private theorem at3205687 : Packed 3205687 :=
  packed_of_table table3205687 (by decide +kernel) ⟨p10276429141873,p10276429141387,p10276429141777,p10276429141361,p10276429137959,p10276429134043,p10276429117063,p10276429085123,True.intro⟩ (by decide +kernel)

theorem span3205687 {m : ℕ} (lo : 3205687 ≤ m) (hi : m < 3205703) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205687
  · simpa only [same] using at3205687
  · exact False.elim (no_prime_in_gap (start:=3205688) (ds:=[2,3,2,89,2,43,2,3,2,11,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205703 : List Entry := [⟨2,2,4,10276531724201⟩,⟨3,10,6,10276531724093⟩,⟨11,12,7,10276531723907⟩,⟨27,18,10,10276531718627⟩,⟨2,8,2,10276531724189⟩,⟨3,6,8,10276531723763⟩,⟨11,16,3,10276531723229⟩,⟨27,11,12,10276531703411⟩]
private theorem at3205703 : Packed 3205703 :=
  packed_of_table table3205703 (by decide +kernel) ⟨p10276531724201,p10276531724093,p10276531723907,p10276531718627,p10276531724189,p10276531723763,p10276531723229,p10276531703411,True.intro⟩ (by decide +kernel)

theorem span3205703 {m : ℕ} (lo : 3205703 ≤ m) (hi : m < 3205751) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205703
  · simpa only [same] using at3205703
  · exact False.elim (no_prime_in_gap (start:=3205704) (ds:=[2,5,2,3,2,13,2,179,2,3,2,5,2,23,2,3,2,71,2,211,2,3,2,7,2,47,2,3,2,61,2,5,2,3,2,491,2,7,2,3,2,5,2,29,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
