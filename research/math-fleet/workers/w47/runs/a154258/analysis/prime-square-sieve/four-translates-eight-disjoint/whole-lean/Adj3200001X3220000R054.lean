import AdjacentEightKernel
import Adj3200001X3220000P249
import Adj3200001X3220000P250

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3207779 : List Entry := [⟨2,4,7,10289846112671⟩,⟨3,6,4,10289846112827⟩,⟨11,10,9,10289846111641⟩,⟨27,13,3,10289846112631⟩,⟨2,5,8,10289846112397⟩,⟨3,11,6,10289846112691⟩,⟨11,18,2,10289846110267⟩,⟨27,3,10,10289846109841⟩]
private theorem at3207779 : Packed 3207779 :=
  packed_of_table table3207779 (by decide +kernel) ⟨p10289846112671,p10289846112827,p10289846111641,p10289846112631,p10289846112397,p10289846112691,p10289846110267,p10289846109841,True.intro⟩ (by decide +kernel)

theorem span3207779 {m : ℕ} (lo : 3207779 ≤ m) (hi : m < 3207791) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207779
  · simpa only [same] using at3207779
  · exact False.elim (no_prime_in_gap (start:=3207780) (ds:=[2,17,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207791 : List Entry := [⟨2,7,7,10289923099501⟩,⟨3,13,6,10289923099387⟩,⟨11,12,5,10289923099523⟩,⟨27,11,9,10289923098463⟩,⟨2,19,4,10289923095493⟩,⟨3,15,10,10289923096049⟩,⟨11,18,8,10289923096667⟩,⟨27,4,12,10289923078969⟩]
private theorem at3207791 : Packed 3207791 :=
  packed_of_table table3207791 (by decide +kernel) ⟨p10289923099501,p10289923099387,p10289923099523,p10289923098463,p10289923095493,p10289923096049,p10289923096667,p10289923078969,True.intro⟩ (by decide +kernel)

theorem span3207791 {m : ℕ} (lo : 3207791 ≤ m) (hi : m < 3207803) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207791
  · simpa only [same] using at3207791
  · exact False.elim (no_prime_in_gap (start:=3207792) (ds:=[2,1709,2,3,2,47,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207803 : List Entry := [⟨2,10,4,10290000086747⟩,⟨3,11,3,10290000086719⟩,⟨11,4,9,10290000085661⟩,⟨27,9,7,10290000086633⟩,⟨2,17,2,10290000085213⟩,⟨3,6,8,10290000086363⟩,⟨11,15,11,10290000078289⟩,⟨27,19,6,10290000082591⟩]
private theorem at3207803 : Packed 3207803 :=
  packed_of_table table3207803 (by decide +kernel) ⟨p10290000086747,p10290000086719,p10290000085661,p10290000086633,p10290000085213,p10290000086363,p10290000078289,p10290000082591,True.intro⟩ (by decide +kernel)

theorem span3207803 {m : ℕ} (lo : 3207803 ≤ m) (hi : m < 3207817) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207803
  · simpa only [same] using at3207803
  · exact False.elim (no_prime_in_gap (start:=3207804) (ds:=[2,5,2,3,2,11,2,263,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3207817 : List Entry := [⟨2,7,8,10290089905037⟩,⟨3,11,3,10290089905399⟩,⟨11,16,6,10290089904449⟩,⟨27,15,13,10290089850617⟩,⟨2,23,11,10290089868913⟩,⟨3,18,2,10290089902907⟩,⟨11,2,9,10290089904343⟩,⟨27,6,14,10290089763379⟩]
private theorem at3207817 : Packed 3207817 :=
  packed_of_table table3207817 (by decide +kernel) ⟨p10290089905037,p10290089905399,p10290089904449,p10290089850617,p10290089868913,p10290089902907,p10290089904343,p10290089763379,True.intro⟩ (by decide +kernel)

theorem span3207817 {m : ℕ} (lo : 3207817 ≤ m) (hi : m < 3207847) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207817
  · simpa only [same] using at3207817
  · exact False.elim (no_prime_in_gap (start:=3207818) (ds:=[2,3,2,149,2,467,2,3,2,7,2,613,2,3,2,23,2,5,2,3,2,73,2,7,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3207847 : List Entry := [⟨2,4,7,10290282375239⟩,⟨3,10,6,10290282375293⟩,⟨11,16,9,10290282373277⟩,⟨27,12,4,10290282375283⟩,⟨2,23,10,10290282343729⟩,⟨3,18,5,10290282372803⟩,⟨11,20,3,10290282368651⟩,⟨27,3,11,10290282367513⟩]
private theorem at3207847 : Packed 3207847 :=
  packed_of_table table3207847 (by decide +kernel) ⟨p10290282375239,p10290282375293,p10290282373277,p10290282375283,p10290282343729,p10290282372803,p10290282368651,p10290282367513,True.intro⟩ (by decide +kernel)

theorem span3207847 {m : ℕ} (lo : 3207847 ≤ m) (hi : m < 3207857) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207847
  · simpa only [same] using at3207847
  · exact False.elim (no_prime_in_gap (start:=3207848) (ds:=[2,3,2,71,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207857 : List Entry := [⟨2,2,4,10290346532441⟩,⟨3,5,3,10290346532443⟩,⟨11,7,6,10290346532383⟩,⟨27,6,8,10290346532027⟩,⟨2,17,2,10290346530853⟩,⟨3,3,7,10290346532281⟩,⟨11,9,10,10290346529401⟩,⟨27,21,11,10290346513609⟩]
private theorem at3207857 : Packed 3207857 :=
  packed_of_table table3207857 (by decide +kernel) ⟨p10290346532441,p10290346532443,p10290346532383,p10290346532027,p10290346530853,p10290346532281,p10290346529401,p10290346513609,True.intro⟩ (by decide +kernel)

theorem span3207857 {m : ℕ} (lo : 3207857 ≤ m) (hi : m < 3207899) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207857
  · simpa only [same] using at3207857
  · exact False.elim (no_prime_in_gap (start:=3207858) (ds:=[2,179,2,3,2,37,2,5,2,3,2,7,2,1201,2,3,2,5,2,1361,2,3,2,41,2,7,2,3,2,97,2,59,2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207899 : List Entry := [⟨2,5,4,10290615994189⟩,⟨3,17,3,10290615992603⟩,⟨11,9,2,10290615994177⟩,⟨27,14,6,10290615993787⟩,⟨2,16,5,10290615993191⟩,⟨3,3,10,10290615991177⟩,⟨11,12,7,10290615993899⟩,⟨27,7,9,10290615993059⟩]
private theorem at3207899 : Packed 3207899 :=
  packed_of_table table3207899 (by decide +kernel) ⟨p10290615994189,p10290615992603,p10290615994177,p10290615993787,p10290615993191,p10290615991177,p10290615993899,p10290615993059,True.intro⟩ (by decide +kernel)

theorem span3207899 {m : ℕ} (lo : 3207899 ≤ m) (hi : m < 3207901) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207899
  · simpa only [same] using at3207899
  · exact False.elim (no_prime_in_gap (start:=3207900) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3207901 : List Entry := [⟨2,10,4,10290628825739⟩,⟨3,7,3,10290628825787⟩,⟨11,12,2,10290628825667⟩,⟨27,14,6,10290628825387⟩,⟨2,17,5,10290628824181⟩,⟨3,21,11,10290628806937⟩,⟨11,15,7,10290628825033⟩,⟨27,3,10,10290628822801⟩]
private theorem at3207901 : Packed 3207901 :=
  packed_of_table table3207901 (by decide +kernel) ⟨p10290628825739,p10290628825787,p10290628825667,p10290628825387,p10290628824181,p10290628806937,p10290628825033,p10290628822801,True.intro⟩ (by decide +kernel)

theorem span3207901 {m : ℕ} (lo : 3207901 ≤ m) (hi : m < 3207913) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207901
  · simpa only [same] using at3207901
  · exact False.elim (no_prime_in_gap (start:=3207902) (ds:=[2,3,2,5,2,1399,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3207913 : List Entry := [⟨2,11,4,10290705815473⟩,⟨3,9,5,10290705815513⟩,⟨11,20,3,10290705808811⟩,⟨27,5,6,10290705815527⟩,⟨2,8,7,10290705815381⟩,⟨3,6,8,10290705815123⟩,⟨11,2,12,10290705794843⟩,⟨27,17,9,10290705812843⟩]
private theorem at3207913 : Packed 3207913 :=
  packed_of_table table3207913 (by decide +kernel) ⟨p10290705815473,p10290705815513,p10290705808811,p10290705815527,p10290705815381,p10290705815123,p10290705794843,p10290705812843,True.intro⟩ (by decide +kernel)

theorem span3207913 {m : ℕ} (lo : 3207913 ≤ m) (hi : m < 3207923) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207913
  · simpa only [same] using at3207913
  · exact False.elim (no_prime_in_gap (start:=3207914) (ds:=[2,3,2,17,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3207923 : List Entry := [⟨2,2,4,10290769973921⟩,⟨3,15,7,10290769973153⟩,⟨11,16,3,10290769972949⟩,⟨27,3,8,10290769973513⟩,⟨2,10,5,10290769973851⟩,⟨3,17,6,10290769972271⟩,⟨11,4,9,10290769972781⟩,⟨27,18,2,10290769971371⟩]
private theorem at3207923 : Packed 3207923 :=
  packed_of_table table3207923 (by decide +kernel) ⟨p10290769973921,p10290769973153,p10290769972949,p10290769973513,p10290769973851,p10290769972271,p10290769972781,p10290769971371,True.intro⟩ (by decide +kernel)

theorem span3207923 {m : ℕ} (lo : 3207923 ≤ m) (hi : m < 3207943) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3207923
  · simpa only [same] using at3207923
  · exact False.elim (no_prime_in_gap (start:=3207924) (ds:=[2,5,2,3,2,43,2,53,2,3,2,5,2,37,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
