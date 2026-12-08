import AdjacentEightKernel
import Adj3200001X3220000P236
import Adj3200001X3220000P237

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3205751 : List Entry := [⟨2,5,8,10276839473557⟩,⟨3,12,4,10276839473851⟩,⟨11,15,5,10276839473377⟩,⟨27,9,2,10276839473993⟩,⟨2,10,13,10276839419659⟩,⟨3,6,7,10276839473827⟩,⟨11,16,6,10276839472961⟩,⟨27,2,9,10276839472871⟩]
private theorem at3205751 : Packed 3205751 :=
  packed_of_table table3205751 (by decide +kernel) ⟨p10276839473557,p10276839473851,p10276839473377,p10276839473993,p10276839419659,p10276839473827,p10276839472961,p10276839472871,True.intro⟩ (by decide +kernel)

theorem span3205751 {m : ℕ} (lo : 3205751 ≤ m) (hi : m < 3205759) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205751
  · simpa only [same] using at3205751
  · exact False.elim (no_prime_in_gap (start:=3205752) (ds:=[2,97,2,3,2,139,2]) (by decide +kernel) (by omega) hi prime)

private def table3205759 : List Entry := [⟨2,5,4,10276890766069⟩,⟨3,11,6,10276890765931⟩,⟨11,10,3,10276890766033⟩,⟨27,7,9,10276890764939⟩,⟨2,2,7,10276890765913⟩,⟨3,3,8,10276890765641⟩,⟨11,12,5,10276890765923⟩,⟨27,21,2,10276890755161⟩]
private theorem at3205759 : Packed 3205759 :=
  packed_of_table table3205759 (by decide +kernel) ⟨p10276890766069,p10276890765931,p10276890766033,p10276890764939,p10276890765913,p10276890765641,p10276890765923,p10276890755161,True.intro⟩ (by decide +kernel)

theorem span3205759 {m : ℕ} (lo : 3205759 ≤ m) (hi : m < 3205777) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205759
  · simpa only [same] using at3205759
  · exact False.elim (no_prime_in_gap (start:=3205760) (ds:=[2,3,2,11,2,5,2,3,2,7,2,229,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3205777 : List Entry := [⟨2,2,7,10277006173561⟩,⟨3,15,2,10277006173121⟩,⟨11,16,6,10277006172689⟩,⟨27,12,8,10277006173171⟩,⟨2,17,5,10277006172109⟩,⟨3,13,9,10277006172343⟩,⟨11,6,16,10277005199563⟩,⟨27,3,10,10277006170729⟩]
private theorem at3205777 : Packed 3205777 :=
  packed_of_table table3205777 (by decide +kernel) ⟨p10277006173561,p10277006173121,p10277006172689,p10277006173171,p10277006172109,p10277006172343,p10277005199563,p10277006170729,True.intro⟩ (by decide +kernel)

theorem span3205777 {m : ℕ} (lo : 3205777 ≤ m) (hi : m < 3205789) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205777
  · simpa only [same] using at3205777
  · exact False.elim (no_prime_in_gap (start:=3205778) (ds:=[2,3,2,197,2,7,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3205789 : List Entry := [⟨2,5,4,10277083112509⟩,⟨3,11,6,10277083112371⟩,⟨11,9,8,10277083112057⟩,⟨27,13,3,10277083112311⟩,⟨2,2,7,10277083112353⟩,⟨3,10,9,10277083111313⟩,⟨11,18,2,10277083109947⟩,⟨27,3,10,10277083109521⟩]
private theorem at3205789 : Packed 3205789 :=
  packed_of_table table3205789 (by decide +kernel) ⟨p10277083112509,p10277083112371,p10277083112057,p10277083112311,p10277083112353,p10277083111313,p10277083109947,p10277083109521,True.intro⟩ (by decide +kernel)

theorem span3205789 {m : ℕ} (lo : 3205789 ≤ m) (hi : m < 3205793) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205789
  · simpa only [same] using at3205789
  · exact False.elim (no_prime_in_gap (start:=3205790) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205793 : List Entry := [⟨2,5,4,10277108758837⟩,⟨3,9,7,10277108758649⟩,⟨11,7,6,10277108758783⟩,⟨27,19,9,10277108753539⟩,⟨2,20,13,10277108697797⟩,⟨3,6,10,10277108755819⟩,⟨11,12,5,10277108758691⟩,⟨27,4,12,10277108738137⟩]
private theorem at3205793 : Packed 3205793 :=
  packed_of_table table3205793 (by decide +kernel) ⟨p10277108758837,p10277108758649,p10277108758783,p10277108753539,p10277108697797,p10277108755819,p10277108758691,p10277108738137,True.intro⟩ (by decide +kernel)

theorem span3205793 {m : ℕ} (lo : 3205793 ≤ m) (hi : m < 3205837) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205793
  · simpa only [same] using at3205793
  · exact False.elim (no_prime_in_gap (start:=3205794) (ds:=[2,5,2,3,2,109,2,619,2,3,2,5,2,11,2,3,2,7,2,13,2,3,2,1489,2,839,2,3,2,47,2,5,2,3,2,11,2,41,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3205837 : List Entry := [⟨2,2,7,10277390870401⟩,⟨3,15,5,10277390869937⟩,⟨11,3,8,10277390870137⟩,⟨27,7,6,10277390870519⟩,⟨2,16,2,10277390869583⟩,⟨3,6,10,10277390867539⟩,⟨11,13,12,10277390849611⟩,⟨27,12,4,10277390870443⟩]
private theorem at3205837 : Packed 3205837 :=
  packed_of_table table3205837 (by decide +kernel) ⟨p10277390870401,p10277390869937,p10277390870137,p10277390870519,p10277390869583,p10277390867539,p10277390849611,p10277390870443,True.intro⟩ (by decide +kernel)

theorem span3205837 {m : ℕ} (lo : 3205837 ≤ m) (hi : m < 3205849) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205837
  · simpa only [same] using at3205837
  · exact False.elim (no_prime_in_gap (start:=3205838) (ds:=[2,3,2,101,2,17,2,3,2,233,2]) (by decide +kernel) (by omega) hi prime)

private def table3205849 : List Entry := [⟨2,7,4,10277467810781⟩,⟨3,15,2,10277467810193⟩,⟨11,12,7,10277467810499⟩,⟨27,18,5,10277467808219⟩,⟨2,10,8,10277467810307⟩,⟨3,11,9,10277467809559⟩,⟨11,16,6,10277467809761⟩,⟨27,19,3,10277467806643⟩]
private theorem at3205849 : Packed 3205849 :=
  packed_of_table table3205849 (by decide +kernel) ⟨p10277467810781,p10277467810193,p10277467810499,p10277467808219,p10277467810307,p10277467809559,p10277467809761,p10277467806643,True.intro⟩ (by decide +kernel)

theorem span3205849 {m : ℕ} (lo : 3205849 ≤ m) (hi : m < 3205859) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205849
  · simpa only [same] using at3205849
  · exact False.elim (no_prime_in_gap (start:=3205850) (ds:=[2,3,2,7,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205859 : List Entry := [⟨2,4,2,10277531927879⟩,⟨3,3,8,10277531927441⟩,⟨11,9,4,10277531927849⟩,⟨27,2,6,10277531927843⟩,⟨2,7,7,10277531927701⟩,⟨3,15,5,10277531927249⟩,⟨11,20,3,10277531921123⟩,⟨27,21,10,10277531913937⟩]
private theorem at3205859 : Packed 3205859 :=
  packed_of_table table3205859 (by decide +kernel) ⟨p10277531927879,p10277531927441,p10277531927849,p10277531927843,p10277531927701,p10277531927249,p10277531921123,p10277531913937,True.intro⟩ (by decide +kernel)

theorem span3205859 {m : ℕ} (lo : 3205859 ≤ m) (hi : m < 3205871) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205859
  · simpa only [same] using at3205859
  · exact False.elim (no_prime_in_gap (start:=3205860) (ds:=[2,127,2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3205871 : List Entry := [⟨2,14,4,10277608868257⟩,⟨3,10,9,10277608867433⟩,⟨11,17,6,10277608866991⟩,⟨27,18,5,10277608866059⟩,⟨2,13,8,10277608867969⟩,⟨3,3,13,10277608814353⟩,⟨11,7,12,10277608847903⟩,⟨27,6,14,10277608726531⟩]
private theorem at3205871 : Packed 3205871 :=
  packed_of_table table3205871 (by decide +kernel) ⟨p10277608868257,p10277608867433,p10277608866991,p10277608866059,p10277608867969,p10277608814353,p10277608847903,p10277608726531,True.intro⟩ (by decide +kernel)

theorem span3205871 {m : ℕ} (lo : 3205871 ≤ m) (hi : m < 3205879) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205871
  · simpa only [same] using at3205871
  · exact False.elim (no_prime_in_gap (start:=3205872) (ds:=[2,11,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3205879 : List Entry := [⟨2,4,2,10277660162639⟩,⟨3,3,11,10277660154721⟩,⟨11,10,6,10277660162533⟩,⟨27,6,8,10277660162219⟩,⟨2,16,13,10277660107367⟩,⟨3,21,7,10277660151529⟩,⟨11,18,4,10277660160059⟩,⟨27,5,9,10277660161507⟩]
private theorem at3205879 : Packed 3205879 :=
  packed_of_table table3205879 (by decide +kernel) ⟨p10277660162639,p10277660154721,p10277660162533,p10277660162219,p10277660107367,p10277660151529,p10277660160059,p10277660161507,True.intro⟩ (by decide +kernel)

theorem span3205879 {m : ℕ} (lo : 3205879 ≤ m) (hi : m < 3205897) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3205879
  · simpa only [same] using at3205879
  · exact False.elim (no_prime_in_gap (start:=3205880) (ds:=[2,3,2,59,2,5,2,3,2,19,2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
