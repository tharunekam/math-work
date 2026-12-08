import AdjacentEightKernel
import Adj3200001X3220000P267
import Adj3200001X3220000P268

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3210959 : List Entry := [⟨2,2,5,10310257699657⟩,⟨3,14,9,10310257698151⟩,⟨11,10,3,10310257699633⟩,⟨27,13,6,10310257699411⟩,⟨2,17,10,10310257695061⟩,⟨3,8,12,10310257678927⟩,⟨11,15,2,10310257699081⟩,⟨27,12,8,10310257699123⟩]
private theorem at3210959 : Packed 3210959 :=
  packed_of_table table3210959 (by decide +kernel) ⟨p10310257699657,p10310257698151,p10310257699633,p10310257699411,p10310257695061,p10310257678927,p10310257699081,p10310257699123,True.intro⟩ (by decide +kernel)

theorem span3210959 {m : ℕ} (lo : 3210959 ≤ m) (hi : m < 3211001) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3210959
  · simpa only [same] using at3210959
  · exact False.elim (no_prime_in_gap (start:=3210960) (ds:=[2,13,2,3,2,5,2,29,2,3,2,37,2,233,2,3,2,7,2,61,2,3,2,1543,2,5,2,3,2,1049,2,7,2,3,2,5,2,41,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211001 : List Entry := [⟨2,10,5,10310527421923⟩,⟨3,9,7,10310527421801⟩,⟨11,18,2,10310527419427⟩,⟨27,14,3,10310527421647⟩,⟨2,17,10,10310527417381⟩,⟨3,8,12,10310527401247⟩,⟨11,20,6,10310527415183⟩,⟨27,2,9,10310527420871⟩]
private theorem at3211001 : Packed 3211001 :=
  packed_of_table table3211001 (by decide +kernel) ⟨p10310527421923,p10310527421801,p10310527419427,p10310527421647,p10310527417381,p10310527401247,p10310527415183,p10310527420871,True.intro⟩ (by decide +kernel)

theorem span3211001 {m : ℕ} (lo : 3211001 ≤ m) (hi : m < 3211003) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211001
  · simpa only [same] using at3211001
  · exact False.elim (no_prime_in_gap (start:=3211002) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3211003 : List Entry := [⟨2,11,4,10310540265913⟩,⟨3,17,3,10310540264411⟩,⟨11,4,9,10310540264861⟩,⟨27,7,6,10310540265959⟩,⟨2,16,2,10310540265023⟩,⟨3,21,7,10310540254897⟩,⟨11,9,10,10310540262961⟩,⟨27,12,8,10310540265451⟩]
private theorem at3211003 : Packed 3211003 :=
  packed_of_table table3211003 (by decide +kernel) ⟨p10310540265913,p10310540264411,p10310540264861,p10310540265959,p10310540265023,p10310540254897,p10310540262961,p10310540265451,True.intro⟩ (by decide +kernel)

theorem span3211003 {m : ℕ} (lo : 3211003 ≤ m) (hi : m < 3211009) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211003
  · simpa only [same] using at3211003
  · exact False.elim (no_prime_in_gap (start:=3211004) (ds:=[2,3,2,23,2]) (by decide +kernel) (by omega) hi prime)

private def table3211009 : List Entry := [⟨2,10,7,10310578797859⟩,⟨3,12,4,10310578797931⟩,⟨11,16,9,10310578795949⟩,⟨27,17,6,10310578796447⟩,⟨2,11,8,10310578797553⟩,⟨3,21,10,10310578784113⟩,⟨11,23,3,10310578769431⟩,⟨27,18,2,10310578795523⟩]
private theorem at3211009 : Packed 3211009 :=
  packed_of_table table3211009 (by decide +kernel) ⟨p10310578797859,p10310578797931,p10310578795949,p10310578796447,p10310578797553,p10310578784113,p10310578769431,p10310578795523,True.intro⟩ (by decide +kernel)

theorem span3211009 {m : ℕ} (lo : 3211009 ≤ m) (hi : m < 3211027) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211009
  · simpa only [same] using at3211009
  · exact False.elim (no_prime_in_gap (start:=3211010) (ds:=[2,3,2,13,2,5,2,3,2,7,2,11,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3211027 : List Entry := [⟨2,2,8,10310694394289⟩,⟨3,11,6,10310694394579⟩,⟨11,9,5,10310694394681⟩,⟨27,3,10,10310694391729⟩,⟨2,20,13,10310694333677⟩,⟨3,15,7,10310694393953⟩,⟨11,14,12,10310694373627⟩,⟨27,19,9,10310694389419⟩]
private theorem at3211027 : Packed 3211027 :=
  packed_of_table table3211027 (by decide +kernel) ⟨p10310694394289,p10310694394579,p10310694394681,p10310694391729,p10310694333677,p10310694393953,p10310694373627,p10310694389419,True.intro⟩ (by decide +kernel)

theorem span3211027 {m : ℕ} (lo : 3211027 ≤ m) (hi : m < 3211037) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211027
  · simpa only [same] using at3211027
  · exact False.elim (no_prime_in_gap (start:=3211028) (ds:=[2,3,2,89,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211037 : List Entry := [⟨2,10,4,10310758615307⟩,⟨3,5,3,10310758615363⟩,⟨11,7,6,10310758615303⟩,⟨27,3,8,10310758614953⟩,⟨2,8,7,10310758615181⟩,⟨3,18,2,10310758612787⟩,⟨11,16,9,10310758613237⟩,⟨27,6,11,10310758607467⟩]
private theorem at3211037 : Packed 3211037 :=
  packed_of_table table3211037 (by decide +kernel) ⟨p10310758615307,p10310758615363,p10310758615303,p10310758614953,p10310758615181,p10310758612787,p10310758613237,p10310758607467,True.intro⟩ (by decide +kernel)

theorem span3211037 {m : ℕ} (lo : 3211037 ≤ m) (hi : m < 3211049) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211037
  · simpa only [same] using at3211037
  · exact False.elim (no_prime_in_gap (start:=3211038) (ds:=[2,13,2,3,2,11,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211049 : List Entry := [⟨2,4,2,10310835680399⟩,⟨3,6,5,10310835680371⟩,⟨11,9,7,10310835680209⟩,⟨27,13,3,10310835680191⟩,⟨2,16,10,10310835676391⟩,⟨3,18,11,10310835669899⟩,⟨11,17,6,10310835678751⟩,⟨27,2,9,10310835679271⟩]
private theorem at3211049 : Packed 3211049 :=
  packed_of_table table3211049 (by decide +kernel) ⟨p10310835680399,p10310835680371,p10310835680209,p10310835680191,p10310835676391,p10310835669899,p10310835678751,p10310835679271,True.intro⟩ (by decide +kernel)

theorem span3211049 {m : ℕ} (lo : 3211049 ≤ m) (hi : m < 3211069) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211049
  · simpa only [same] using at3211049
  · exact False.elim (no_prime_in_gap (start:=3211050) (ds:=[2,73,2,3,2,5,2,19,2,3,2,7,2,1451,2,3,2,313,2]) (by decide +kernel) (by omega) hi prime)

private def table3211069 : List Entry := [⟨2,5,4,10310964122749⟩,⟨3,7,6,10310964122687⟩,⟨11,9,8,10310964122297⟩,⟨27,13,9,10310964121399⟩,⟨2,17,10,10310964118141⟩,⟨3,19,3,10310964118579⟩,⟨11,10,12,10310964101981⟩,⟨27,21,5,10310964111817⟩]
private theorem at3211069 : Packed 3211069 :=
  packed_of_table table3211069 (by decide +kernel) ⟨p10310964122749,p10310964122687,p10310964122297,p10310964121399,p10310964118141,p10310964118579,p10310964101981,p10310964111817,True.intro⟩ (by decide +kernel)

theorem span3211069 {m : ℕ} (lo : 3211069 ≤ m) (hi : m < 3211123) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211069
  · simpa only [same] using at3211069
  · exact False.elim (no_prime_in_gap (start:=3211070) (ds:=[2,3,2,31,2,5,2,3,2,17,2,179,2,3,2,5,2,11,2,3,2,13,2,101,2,3,2,971,2,23,2,3,2,7,2,5,2,3,2,11,2,43,2,3,2,5,2,7,2,3,2,113,2]) (by decide +kernel) (by omega) hi prime)

private def table3211123 : List Entry := [⟨2,7,10,10311310918093⟩,⟨3,6,5,10311310921099⟩,⟨11,15,2,10311310920529⟩,⟨27,13,3,10311310920919⟩,⟨2,4,13,10311310866839⟩,⟨3,21,4,10311310910177⟩,⟨11,17,6,10311310919479⟩,⟨27,19,9,10311310915819⟩]
private theorem at3211123 : Packed 3211123 :=
  packed_of_table table3211123 (by decide +kernel) ⟨p10311310918093,p10311310921099,p10311310920529,p10311310920919,p10311310866839,p10311310910177,p10311310919479,p10311310915819,True.intro⟩ (by decide +kernel)

theorem span3211123 {m : ℕ} (lo : 3211123 ≤ m) (hi : m < 3211127) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211123
  · simpa only [same] using at3211123
  · exact False.elim (no_prime_in_gap (start:=3211124) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3211127 : List Entry := [⟨2,10,4,10311336610067⟩,⟨3,9,2,10311336610097⟩,⟨11,18,5,10311336607531⟩,⟨27,7,6,10311336610079⟩,⟨2,2,7,10311336609961⟩,⟨3,3,8,10311336609689⟩,⟨11,15,11,10311336601609⟩,⟨27,13,3,10311336609919⟩]
private theorem at3211127 : Packed 3211127 :=
  packed_of_table table3211127 (by decide +kernel) ⟨p10311336610067,p10311336610097,p10311336607531,p10311336610079,p10311336609961,p10311336609689,p10311336601609,p10311336609919,True.intro⟩ (by decide +kernel)

theorem span3211127 {m : ℕ} (lo : 3211127 ≤ m) (hi : m < 3211129) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3211127
  · simpa only [same] using at3211127
  · exact False.elim (no_prime_in_gap (start:=3211128) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
