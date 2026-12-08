import AdjacentEightKernel
import Adj3200001X3220000P243
import Adj3200001X3220000P244

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3206891 : List Entry := [⟨2,5,4,10284149885869⟩,⟨3,12,8,10284149885299⟩,⟨11,9,5,10284149885833⟩,⟨27,15,2,10284149885297⟩,⟨2,17,10,10284149881261⟩,⟨3,3,11,10284149877961⟩,⟨11,10,6,10284149885773⟩,⟨27,2,9,10284149884751⟩]
private theorem at3206891 : Packed 3206891 :=
  packed_of_table table3206891 (by decide +kernel) ⟨p10284149885869,p10284149885299,p10284149885833,p10284149885297,p10284149881261,p10284149877961,p10284149885773,p10284149884751,True.intro⟩ (by decide +kernel)

theorem span3206891 {m : ℕ} (lo : 3206891 ≤ m) (hi : m < 3206893) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206891
  · simpa only [same] using at3206891
  · exact False.elim (no_prime_in_gap (start:=3206892) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3206893 : List Entry := [⟨2,4,11,10284162705527⟩,⟨3,3,4,10284162713441⟩,⟨11,7,3,10284162713443⟩,⟨27,11,6,10284162713323⟩,⟨2,20,13,10284162652397⟩,⟨3,17,9,10284162710699⟩,⟨11,15,8,10284162712409⟩,⟨27,9,7,10284162713273⟩]
private theorem at3206893 : Packed 3206893 :=
  packed_of_table table3206893 (by decide +kernel) ⟨p10284162705527,p10284162713441,p10284162713443,p10284162713323,p10284162652397,p10284162710699,p10284162712409,p10284162713273,True.intro⟩ (by decide +kernel)

theorem span3206893 {m : ℕ} (lo : 3206893 ≤ m) (hi : m < 3206899) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206893
  · simpa only [same] using at3206893
  · exact False.elim (no_prime_in_gap (start:=3206894) (ds:=[2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3206899 : List Entry := [⟨2,14,4,10284201195817⟩,⟨3,7,3,10284201196187⟩,⟨11,12,7,10284201195899⟩,⟨27,9,10,10284201193169⟩,⟨2,19,8,10284201191581⟩,⟨3,17,6,10284201194543⟩,⟨11,15,2,10284201195601⟩,⟨27,21,5,10284201185257⟩]
private theorem at3206899 : Packed 3206899 :=
  packed_of_table table3206899 (by decide +kernel) ⟨p10284201195817,p10284201196187,p10284201195899,p10284201193169,p10284201191581,p10284201194543,p10284201195601,p10284201185257,True.intro⟩ (by decide +kernel)

theorem span3206899 {m : ℕ} (lo : 3206899 ≤ m) (hi : m < 3206909) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206899
  · simpa only [same] using at3206899
  · exact False.elim (no_prime_in_gap (start:=3206900) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206909 : List Entry := [⟨2,5,4,10284265334269⟩,⟨3,3,5,10284265334257⟩,⟨11,9,8,10284265333817⟩,⟨27,13,9,10284265332919⟩,⟨2,8,2,10284265334261⟩,⟨3,6,7,10284265334107⟩,⟨11,11,12,10284265313467⟩,⟨27,19,6,10284265330063⟩]
private theorem at3206909 : Packed 3206909 :=
  packed_of_table table3206909 (by decide +kernel) ⟨p10284265334269,p10284265334257,p10284265333817,p10284265332919,p10284265334261,p10284265334107,p10284265313467,p10284265330063,True.intro⟩ (by decide +kernel)

theorem span3206909 {m : ℕ} (lo : 3206909 ≤ m) (hi : m < 3206911) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206909
  · simpa only [same] using at3206909
  · exact False.elim (no_prime_in_gap (start:=3206910) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3206911 : List Entry := [⟨2,2,8,10284278161481⟩,⟨3,6,4,10284278161907⟩,⟨11,12,5,10284278161763⟩,⟨27,22,3,10284278144233⟩,⟨2,8,13,10284278107613⟩,⟨3,13,6,10284278161627⟩,⟨11,14,12,10284278140819⟩,⟨27,21,11,10284278143081⟩]
private theorem at3206911 : Packed 3206911 :=
  packed_of_table table3206911 (by decide +kernel) ⟨p10284278161481,p10284278161907,p10284278161763,p10284278144233,p10284278107613,p10284278161627,p10284278140819,p10284278143081,True.intro⟩ (by decide +kernel)

theorem span3206911 {m : ℕ} (lo : 3206911 ≤ m) (hi : m < 3206921) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206911
  · simpa only [same] using at3206911
  · exact False.elim (no_prime_in_gap (start:=3206912) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206921 : List Entry := [⟨2,7,7,10284342300061⟩,⟨3,3,4,10284342300233⟩,⟨11,16,3,10284342299261⟩,⟨27,10,6,10284342300149⟩,⟨2,17,5,10284342298621⟩,⟨3,15,10,10284342296609⟩,⟨11,18,8,10284342297227⟩,⟨27,2,9,10284342299111⟩]
private theorem at3206921 : Packed 3206921 :=
  packed_of_table table3206921 (by decide +kernel) ⟨p10284342300061,p10284342300233,p10284342299261,p10284342300149,p10284342298621,p10284342296609,p10284342297227,p10284342299111,True.intro⟩ (by decide +kernel)

theorem span3206921 {m : ℕ} (lo : 3206921 ≤ m) (hi : m < 3206933) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206921
  · simpa only [same] using at3206921
  · exact False.elim (no_prime_in_gap (start:=3206922) (ds:=[2,641,2,3,2,149,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206933 : List Entry := [⟨2,4,2,10284419266487⟩,⟨3,12,4,10284419266339⟩,⟨11,10,3,10284419266441⟩,⟨27,18,5,10284419263907⟩,⟨2,8,7,10284419266301⟩,⟨3,5,9,10284419265331⟩,⟨11,17,6,10284419264839⟩,⟨27,9,10,10284419263457⟩]
private theorem at3206933 : Packed 3206933 :=
  packed_of_table table3206933 (by decide +kernel) ⟨p10284419266487,p10284419266339,p10284419266441,p10284419263907,p10284419266301,p10284419265331,p10284419264839,p10284419263457,True.intro⟩ (by decide +kernel)

theorem span3206933 {m : ℕ} (lo : 3206933 ≤ m) (hi : m < 3206939) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206933
  · simpa only [same] using at3206933
  · exact False.elim (no_prime_in_gap (start:=3206934) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206939 : List Entry := [⟨2,4,2,10284457749719⟩,⟨3,6,4,10284457749707⟩,⟨11,23,3,10284457721071⟩,⟨27,21,11,10284457730881⟩,⟨2,10,7,10284457749499⟩,⟨3,22,6,10284457731949⟩,⟨11,24,5,10284457703339⟩,⟨27,15,14,10284457607009⟩]
private theorem at3206939 : Packed 3206939 :=
  packed_of_table table3206939 (by decide +kernel) ⟨p10284457749719,p10284457749707,p10284457721071,p10284457730881,p10284457749499,p10284457731949,p10284457703339,p10284457607009,True.intro⟩ (by decide +kernel)

theorem span3206939 {m : ℕ} (lo : 3206939 ≤ m) (hi : m < 3206941) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206939
  · simpa only [same] using at3206939
  · exact False.elim (no_prime_in_gap (start:=3206940) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3206941 : List Entry := [⟨2,8,10,10284470574437⟩,⟨3,9,7,10284470577281⟩,⟨11,20,3,10284470570723⟩,⟨27,10,6,10284470577389⟩,⟨2,23,5,10284470548801⟩,⟨3,3,14,10284470435353⟩,⟨11,5,12,10284470556751⟩,⟨27,2,9,10284470576351⟩]
private theorem at3206941 : Packed 3206941 :=
  packed_of_table table3206941 (by decide +kernel) ⟨p10284470574437,p10284470577281,p10284470570723,p10284470577389,p10284470548801,p10284470435353,p10284470556751,p10284470576351,True.intro⟩ (by decide +kernel)

theorem span3206941 {m : ℕ} (lo : 3206941 ≤ m) (hi : m < 3206971) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206941
  · simpa only [same] using at3206941
  · exact False.elim (no_prime_in_gap (start:=3206942) (ds:=[2,3,2,5,2,359,2,3,2,11,2,19,2,3,2,13,2,7,2,3,2,73,2,5,2,3,2,409,2]) (by decide +kernel) (by omega) hi prime)

private def table3206971 : List Entry := [⟨2,5,4,10284662994829⟩,⟨3,2,6,10284662994779⟩,⟨11,9,7,10284662994649⟩,⟨27,18,10,10284662989259⟩,⟨2,16,5,10284662993831⟩,⟨3,12,8,10284662994259⟩,⟨11,23,3,10284662966191⟩,⟨27,21,2,10284662983921⟩]
private theorem at3206971 : Packed 3206971 :=
  packed_of_table table3206971 (by decide +kernel) ⟨p10284662994829,p10284662994779,p10284662994649,p10284662989259,p10284662993831,p10284662994259,p10284662966191,p10284662983921,True.intro⟩ (by decide +kernel)

theorem span3206971 {m : ℕ} (lo : 3206971 ≤ m) (hi : m < 3206993) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206971
  · simpa only [same] using at3206971
  · exact False.elim (no_prime_in_gap (start:=3206972) (ds:=[2,3,2,5,2,53,2,3,2,31,2,13,2,3,2,7,2,211,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
