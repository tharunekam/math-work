import AdjacentEightKernel
import Adj3200001X3220000P270
import Adj3200001X3220000P271

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3211531 : List Entry := [⟨2,10,7,10313931363739⟩,⟨3,11,3,10313931363871⟩,⟨11,9,10,10313931360913⟩,⟨27,6,8,10313931363539⟩,⟨2,17,5,10313931362341⟩,⟨3,5,9,10313931362803⟩,⟨11,21,4,10313931353017⟩,⟨27,15,2,10313931363377⟩]
private theorem at3211531 : Packed 3211531 :=
  packed_of_table table3211531 (by decide +kernel) ⟨p10313931363739,p10313931363871,p10313931360913,p10313931363539,p10313931362341,p10313931362803,p10313931353017,p10313931363377,True.intro⟩ (by decide +kernel)

theorem span3211531 {m : ℕ} (lo : 3211531 ≤ m) (hi : m < 3211583) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211531
  · simpa only [same] using at3211531
  · exact False.elim (no_prime_in_gap (start:=3211532) (ds:=[2,3,2,5,2,7,2,3,2,43,2,71,2,3,2,29,2,11,2,3,2,929,2,5,2,3,2,13,2,433,2,3,2,5,2,1597,2,3,2,11,2,97,2,3,2,167,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211583 : List Entry := [⟨2,2,7,10314265365721⟩,⟨3,3,11,10314265357969⟩,⟨11,5,12,10314265345159⟩,⟨27,7,9,10314265364747⟩,⟨2,28,14,10314264905951⟩,⟨3,23,6,10314265337171⟩,⟨11,30,4,10314264533851⟩,⟨27,6,10,10314265362883⟩]
private theorem at3211583 : Packed 3211583 :=
  packed_of_table table3211583 (by decide +kernel) ⟨p10314265365721,p10314265357969,p10314265345159,p10314265364747,p10314264905951,p10314265337171,p10314264533851,p10314265362883,True.intro⟩ (by decide +kernel)

theorem span3211583 {m : ℕ} (lo : 3211583 ≤ m) (hi : m < 3211601) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211583
  · simpa only [same] using at3211583
  · exact False.elim (no_prime_in_gap (start:=3211584) (ds:=[2,5,2,3,2,17,2,269,2,3,2,5,2,1033,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211601 : List Entry := [⟨2,4,2,10314380983199⟩,⟨3,3,8,10314380982761⟩,⟨11,12,5,10314380983043⟩,⟨27,13,3,10314380982991⟩,⟨2,7,7,10314380983021⟩,⟨3,2,9,10314380982047⟩,⟨11,15,4,10314380982593⟩,⟨27,18,11,10314380972723⟩]
private theorem at3211601 : Packed 3211601 :=
  packed_of_table table3211601 (by decide +kernel) ⟨p10314380983199,p10314380982761,p10314380983043,p10314380982991,p10314380983021,p10314380982047,p10314380982593,p10314380972723,True.intro⟩ (by decide +kernel)

theorem span3211601 {m : ℕ} (lo : 3211601 ≤ m) (hi : m < 3211603) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211601
  · simpa only [same] using at3211601
  · exact False.elim (no_prime_in_gap (start:=3211602) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3211603 : List Entry := [⟨2,17,10,10314393824989⟩,⟨3,14,6,10314393829171⟩,⟨11,7,9,10314393828451⟩,⟨27,15,7,10314393828857⟩,⟨2,2,11,10314393821689⟩,⟨3,6,8,10314393829163⟩,⟨11,18,5,10314393827011⟩,⟨27,21,2,10314393818689⟩]
private theorem at3211603 : Packed 3211603 :=
  packed_of_table table3211603 (by decide +kernel) ⟨p10314393824989,p10314393829171,p10314393828451,p10314393828857,p10314393821689,p10314393829163,p10314393827011,p10314393818689,True.intro⟩ (by decide +kernel)

theorem span3211603 {m : ℕ} (lo : 3211603 ≤ m) (hi : m < 3211613) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211603
  · simpa only [same] using at3211603
  · exact False.elim (no_prime_in_gap (start:=3211604) (ds:=[2,3,2,7,2,401,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211613 : List Entry := [⟨2,4,2,10314458061767⟩,⟨3,11,6,10314458061619⟩,⟨11,9,10,10314458058721⟩,⟨27,13,9,10314458060407⟩,⟨2,2,13,10314458007481⟩,⟨3,18,11,10314458051267⟩,⟨11,10,12,10314458040989⟩,⟨27,22,3,10314458044081⟩]
private theorem at3211613 : Packed 3211613 :=
  packed_of_table table3211613 (by decide +kernel) ⟨p10314458061767,p10314458061619,p10314458058721,p10314458060407,p10314458007481,p10314458051267,p10314458040989,p10314458044081,True.intro⟩ (by decide +kernel)

theorem span3211613 {m : ℕ} (lo : 3211613 ≤ m) (hi : m < 3211639) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211613
  · simpa only [same] using at3211613
  · exact False.elim (no_prime_in_gap (start:=3211614) (ds:=[2,5,2,3,2,151,2,7,2,3,2,5,2,19,2,3,2,31,2,941,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3211639 : List Entry := [⟨2,2,4,10314625066313⟩,⟨3,11,3,10314625066231⟩,⟨11,15,7,10314625065553⟩,⟨27,17,6,10314625064687⟩,⟨2,7,2,10314625066309⟩,⟨3,3,10,10314625063297⟩,⟨11,18,8,10314625063307⟩,⟨27,20,12,10314625038847⟩]
private theorem at3211639 : Packed 3211639 :=
  packed_of_table table3211639 (by decide +kernel) ⟨p10314625066313,p10314625066231,p10314625065553,p10314625064687,p10314625066309,p10314625063297,p10314625063307,p10314625038847,True.intro⟩ (by decide +kernel)

theorem span3211639 {m : ℕ} (lo : 3211639 ≤ m) (hi : m < 3211667) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211639
  · simpa only [same] using at3211639
  · exact False.elim (no_prime_in_gap (start:=3211640) (ds:=[2,3,2,103,2,5,2,3,2,7,2,23,2,3,2,5,2,17,2,3,2,199,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211667 : List Entry := [⟨2,2,4,10314804918881⟩,⟨3,6,8,10314804918443⟩,⟨11,9,5,10314804918841⟩,⟨27,18,10,10314804913307⟩,⟨2,4,11,10314804910967⟩,⟨3,14,9,10314804917359⟩,⟨11,17,12,10314804896567⟩,⟨27,21,7,10314804907801⟩]
private theorem at3211667 : Packed 3211667 :=
  packed_of_table table3211667 (by decide +kernel) ⟨p10314804918881,p10314804918443,p10314804918841,p10314804913307,p10314804910967,p10314804917359,p10314804896567,p10314804907801,True.intro⟩ (by decide +kernel)

theorem span3211667 {m : ℕ} (lo : 3211667 ≤ m) (hi : m < 3211669) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211667
  · simpa only [same] using at3211667
  · exact False.elim (no_prime_in_gap (start:=3211668) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3211669 : List Entry := [⟨2,8,2,10314817765541⟩,⟨3,19,3,10314817761379⟩,⟨11,15,7,10314817764793⟩,⟨27,18,5,10314817762979⟩,⟨2,5,8,10314817765117⟩,⟨3,24,4,10314817719187⟩,⟨11,16,9,10314817763429⟩,⟨27,9,11,10314817757633⟩]
private theorem at3211669 : Packed 3211669 :=
  packed_of_table table3211669 (by decide +kernel) ⟨p10314817765541,p10314817761379,p10314817764793,p10314817762979,p10314817765117,p10314817719187,p10314817763429,p10314817757633,True.intro⟩ (by decide +kernel)

theorem span3211669 {m : ℕ} (lo : 3211669 ≤ m) (hi : m < 3211673) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211669
  · simpa only [same] using at3211669
  · exact False.elim (no_prime_in_gap (start:=3211670) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211673 : List Entry := [⟨2,7,8,10314843458477⟩,⟨3,6,2,10314843458923⟩,⟨11,12,7,10314843458627⟩,⟨27,10,6,10314843458837⟩,⟨2,4,11,10314843451007⟩,⟨3,5,9,10314843457771⟩,⟨11,18,4,10314843456347⟩,⟨27,15,10,10314843455321⟩]
private theorem at3211673 : Packed 3211673 :=
  packed_of_table table3211673 (by decide +kernel) ⟨p10314843458477,p10314843458923,p10314843458627,p10314843458837,p10314843451007,p10314843457771,p10314843456347,p10314843455321,True.intro⟩ (by decide +kernel)

theorem span3211673 {m : ℕ} (lo : 3211673 ≤ m) (hi : m < 3211717) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211673
  · simpa only [same] using at3211673
  · exact False.elim (no_prime_in_gap (start:=3211674) (ds:=[2,5,2,3,2,1231,2,11,2,3,2,5,2,907,2,3,2,7,2,31,2,3,2,23,2,101,2,3,2,11,2,5,2,3,2,1259,2,37,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3211717 : List Entry := [⟨2,5,4,10315126088077⟩,⟨3,11,3,10315126087999⟩,⟨11,21,8,10315126076713⟩,⟨27,22,6,10315126070341⟩,⟨2,7,7,10315126087909⟩,⟨3,13,9,10315126086703⟩,⟨11,3,16,10315125113929⟩,⟨27,8,12,10315126067359⟩]
private theorem at3211717 : Packed 3211717 :=
  packed_of_table table3211717 (by decide +kernel) ⟨p10315126088077,p10315126087999,p10315126076713,p10315126070341,p10315126087909,p10315126086703,p10315125113929,p10315126067359,True.intro⟩ (by decide +kernel)

theorem span3211717 {m : ℕ} (lo : 3211717 ≤ m) (hi : m < 3211723) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211717
  · simpa only [same] using at3211717
  · exact False.elim (no_prime_in_gap (start:=3211718) (ds:=[2,3,2,29,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
