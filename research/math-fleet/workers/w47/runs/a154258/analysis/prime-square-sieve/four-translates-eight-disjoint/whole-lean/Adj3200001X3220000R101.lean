import AdjacentEightKernel
import Adj3200001X3220000P288
import Adj3200001X3220000P289

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3214777 : List Entry := [⟨2,4,7,10334791159559⟩,⟨3,5,3,10334791159723⟩,⟨11,7,6,10334791159663⟩,⟨27,12,4,10334791159603⟩,⟨2,20,14,10334791010837⟩,⟨3,9,5,10334791159673⟩,⟨11,15,8,10334791158689⟩,⟨27,8,12,10334791138999⟩]
private theorem at3214777 : Packed 3214777 :=
  packed_of_table table3214777 (by decide +kernel) ⟨p10334791159559,p10334791159723,p10334791159663,p10334791159603,p10334791010837,p10334791159673,p10334791158689,p10334791138999,True.intro⟩ (by decide +kernel)

theorem span3214777 {m : ℕ} (lo : 3214777 ≤ m) (hi : m < 3214787) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214777
  · simpa only [same] using at3214777
  · exact False.elim (no_prime_in_gap (start:=3214778) (ds:=[2,3,2,19,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214787 : List Entry := [⟨2,2,4,10334855455361⟩,⟨3,9,5,10334855455313⟩,⟨11,4,9,10334855454221⟩,⟨27,10,6,10334855455277⟩,⟨2,7,2,10334855455357⟩,⟨3,11,3,10334855455279⟩,⟨11,18,10,10334855449771⟩,⟨27,12,8,10334855454811⟩]
private theorem at3214787 : Packed 3214787 :=
  packed_of_table table3214787 (by decide +kernel) ⟨p10334855455361,p10334855455313,p10334855454221,p10334855455277,p10334855455357,p10334855455279,p10334855449771,p10334855454811,True.intro⟩ (by decide +kernel)

theorem span3214787 {m : ℕ} (lo : 3214787 ≤ m) (hi : m < 3214811) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214787
  · simpa only [same] using at3214787
  · exact False.elim (no_prime_in_gap (start:=3214788) (ds:=[2,239,2,3,2,31,2,5,2,3,2,7,2,193,2,3,2,5,2,311,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214811 : List Entry := [⟨2,10,2,10335009765667⟩,⟨3,2,6,10335009765659⟩,⟨11,9,5,10335009765673⟩,⟨27,6,8,10335009765299⟩,⟨2,4,7,10335009765551⟩,⟨3,14,3,10335009765343⟩,⟨11,20,9,10335009757811⟩,⟨27,15,11,10335009757217⟩]
private theorem at3214811 : Packed 3214811 :=
  packed_of_table table3214811 (by decide +kernel) ⟨p10335009765667,p10335009765659,p10335009765673,p10335009765299,p10335009765551,p10335009765343,p10335009757811,p10335009757217,True.intro⟩ (by decide +kernel)

theorem span3214811 {m : ℕ} (lo : 3214811 ≤ m) (hi : m < 3214831) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214811
  · simpa only [same] using at3214811
  · exact False.elim (no_prime_in_gap (start:=3214812) (ds:=[2,7,2,3,2,401,2,17,2,3,2,313,2,5,2,3,2,431,2]) (by decide +kernel) (by omega) hi prime)

private def table3214831 : List Entry := [⟨2,16,7,10335138357407⟩,⟨3,6,4,10335138358547⟩,⟨11,12,2,10335138358427⟩,⟨27,15,5,10335138357953⟩,⟨2,10,11,10335138350587⟩,⟨3,7,6,10335138358487⟩,⟨11,4,9,10335138357413⟩,⟨27,19,3,10335138354403⟩]
private theorem at3214831 : Packed 3214831 :=
  packed_of_table table3214831 (by decide +kernel) ⟨p10335138357407,p10335138358547,p10335138358427,p10335138357953,p10335138350587,p10335138358487,p10335138357413,p10335138354403,True.intro⟩ (by decide +kernel)

theorem span3214831 {m : ℕ} (lo : 3214831 ≤ m) (hi : m < 3214837) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214831
  · simpa only [same] using at3214831
  · exact False.elim (no_prime_in_gap (start:=3214832) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3214837 : List Entry := [⟨2,7,7,10335176936389⟩,⟨3,12,8,10335176935987⟩,⟨11,15,11,10335176928049⟩,⟨27,9,2,10335176936561⟩,⟨2,2,13,10335176882281⟩,⟨3,23,6,10335176907851⟩,⟨11,28,9,10335176617613⟩,⟨27,11,3,10335176936503⟩]
private theorem at3214837 : Packed 3214837 :=
  packed_of_table table3214837 (by decide +kernel) ⟨p10335176936389,p10335176935987,p10335176928049,p10335176936561,p10335176882281,p10335176907851,p10335176617613,p10335176936503,True.intro⟩ (by decide +kernel)

theorem span3214837 {m : ℕ} (lo : 3214837 ≤ m) (hi : m < 3214867) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214837
  · simpa only [same] using at3214837
  · exact False.elim (no_prime_in_gap (start:=3214838) (ds:=[2,3,2,7,2,197,2,3,2,47,2,11,2,3,2,17,2,5,2,3,2,173,2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3214867 : List Entry := [⟨2,10,5,10335369827611⟩,⟨3,11,3,10335369827599⟩,⟨11,17,9,10335369824947⟩,⟨27,5,6,10335369827647⟩,⟨2,7,10,10335369824653⟩,⟨3,12,4,10335369827539⟩,⟨11,21,8,10335369816313⟩,⟨27,18,7,10335369824963⟩]
private theorem at3214867 : Packed 3214867 :=
  packed_of_table table3214867 (by decide +kernel) ⟨p10335369827611,p10335369827599,p10335369824947,p10335369827647,p10335369824653,p10335369827539,p10335369816313,p10335369824963,True.intro⟩ (by decide +kernel)

theorem span3214867 {m : ℕ} (lo : 3214867 ≤ m) (hi : m < 3214877) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214867
  · simpa only [same] using at3214867
  · exact False.elim (no_prime_in_gap (start:=3214868) (ds:=[2,3,2,11,2,271,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214877 : List Entry := [⟨2,4,2,10335434125127⟩,⟨3,6,5,10335434125099⟩,⟨11,2,9,10335434123983⟩,⟨27,5,6,10335434125087⟩,⟨2,13,4,10335434124889⟩,⟨3,9,10,10335434122073⟩,⟨11,25,3,10335434050111⟩,⟨27,21,7,10335434114041⟩]
private theorem at3214877 : Packed 3214877 :=
  packed_of_table table3214877 (by decide +kernel) ⟨p10335434125127,p10335434125099,p10335434123983,p10335434125087,p10335434124889,p10335434122073,p10335434050111,p10335434114041,True.intro⟩ (by decide +kernel)

theorem span3214877 {m : ℕ} (lo : 3214877 ≤ m) (hi : m < 3214879) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214877
  · simpa only [same] using at3214877
  · exact False.elim (no_prime_in_gap (start:=3214878) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3214879 : List Entry := [⟨2,2,5,10335446984617⟩,⟨3,7,3,10335446984627⟩,⟨11,9,4,10335446984609⟩,⟨27,18,2,10335446982083⟩,⟨2,8,7,10335446984453⟩,⟨3,17,6,10335446982983⟩,⟨11,5,12,10335446963911⟩,⟨27,6,11,10335446976739⟩]
private theorem at3214879 : Packed 3214879 :=
  packed_of_table table3214879 (by decide +kernel) ⟨p10335446984617,p10335446984627,p10335446984609,p10335446982083,p10335446984453,p10335446982983,p10335446963911,p10335446976739,True.intro⟩ (by decide +kernel)

theorem span3214879 {m : ℕ} (lo : 3214879 ≤ m) (hi : m < 3214891) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214879
  · simpa only [same] using at3214879
  · exact False.elim (no_prime_in_gap (start:=3214880) (ds:=[2,3,2,7,2,5,2,3,2,157,2]) (by decide +kernel) (by omega) hi prime)

private def table3214891 : List Entry := [⟨2,2,8,10335524141441⟩,⟨3,6,4,10335524141867⟩,⟨11,7,9,10335524140723⟩,⟨27,18,2,10335524139323⟩,⟨2,16,13,10335524086607⟩,⟨3,13,3,10335524141647⟩,⟨11,9,10,10335524138833⟩,⟨27,21,14,10335523988833⟩]
private theorem at3214891 : Packed 3214891 :=
  packed_of_table table3214891 (by decide +kernel) ⟨p10335524141441,p10335524141867,p10335524140723,p10335524139323,p10335524086607,p10335524141647,p10335524138833,p10335523988833,True.intro⟩ (by decide +kernel)

theorem span3214891 {m : ℕ} (lo : 3214891 ≤ m) (hi : m < 3214901) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214891
  · simpa only [same] using at3214891
  · exact False.elim (no_prime_in_gap (start:=3214892) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3214901 : List Entry := [⟨2,10,4,10335588439739⟩,⟨3,3,7,10335588439633⟩,⟨11,9,5,10335588439753⟩,⟨27,7,6,10335588439751⟩,⟨2,5,8,10335588439357⟩,⟨3,11,9,10335588438559⟩,⟨11,12,2,10335588439667⟩,⟨27,14,3,10335588439447⟩]
private theorem at3214901 : Packed 3214901 :=
  packed_of_table table3214901 (by decide +kernel) ⟨p10335588439739,p10335588439633,p10335588439753,p10335588439751,p10335588439357,p10335588438559,p10335588439667,p10335588439447,True.intro⟩ (by decide +kernel)

theorem span3214901 {m : ℕ} (lo : 3214901 ≤ m) (hi : m < 3214903) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3214901
  · simpa only [same] using at3214901
  · exact False.elim (no_prime_in_gap (start:=3214902) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
