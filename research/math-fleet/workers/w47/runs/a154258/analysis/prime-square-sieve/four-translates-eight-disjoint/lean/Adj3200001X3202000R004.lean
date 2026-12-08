import AdjacentEightKernel
import Adj3200001X3202000P033
import Adj3200001X3202000P034

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3202000

private def table3200443 : List Entry := [⟨2,7,4,10242835396229⟩,⟨3,9,2,10242835396217⟩,⟨11,10,3,10242835396201⟩,⟨27,21,8,10242835384889⟩,⟨2,2,7,10242835396081⟩,⟨3,13,9,10242835394863⟩,⟨11,12,5,10242835396091⟩,⟨27,4,12,10242835375537⟩]
private theorem at3200443 : Packed 3200443 :=
  packed_of_table table3200443 (by decide +kernel) ⟨p10242835396229,p10242835396217,p10242835396201,p10242835384889,p10242835396081,p10242835394863,p10242835396091,p10242835375537,True.intro⟩ (by decide +kernel)

theorem span3200443 {m : ℕ} (lo : 3200443 ≤ m) (hi : m < 3200453) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200443
  · simpa only [same] using at3200443
  · exact False.elim (no_prime_in_gap (start:=3200444) (ds:=[2,3,2,43,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200453 : List Entry := [⟨2,5,4,10242899405197⟩,⟨3,11,6,10242899405059⟩,⟨11,9,7,10242899405017⟩,⟨27,18,2,10242899402651⟩,⟨2,17,11,10242899395693⟩,⟨3,7,9,10242899404043⟩,⟨11,16,3,10242899404229⟩,⟨27,3,10,10242899402209⟩]
private theorem at3200453 : Packed 3200453 :=
  packed_of_table table3200453 (by decide +kernel) ⟨p10242899405197,p10242899405059,p10242899405017,p10242899402651,p10242899395693,p10242899404043,p10242899404229,p10242899402209,True.intro⟩ (by decide +kernel)

theorem span3200453 {m : ℕ} (lo : 3200453 ≤ m) (hi : m < 3200459) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200453
  · simpa only [same] using at3200453
  · exact False.elim (no_prime_in_gap (start:=3200454) (ds:=[2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200459 : List Entry := [⟨2,10,5,10242937810603⟩,⟨3,3,8,10242937810241⟩,⟨11,16,3,10242937809701⟩,⟨27,2,6,10242937810643⟩,⟨2,8,7,10242937810493⟩,⟨3,21,10,10242937796713⟩,⟨11,17,9,10242937807939⟩,⟨27,15,11,10242937802177⟩]
private theorem at3200459 : Packed 3200459 :=
  packed_of_table table3200459 (by decide +kernel) ⟨p10242937810603,p10242937810241,p10242937809701,p10242937810643,p10242937810493,p10242937796713,p10242937807939,p10242937802177,True.intro⟩ (by decide +kernel)

theorem span3200459 {m : ℕ} (lo : 3200459 ≤ m) (hi : m < 3200479) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200459
  · simpa only [same] using at3200459
  · exact False.elim (no_prime_in_gap (start:=3200460) (ds:=[2,11,2,3,2,5,2,71,2,3,2,17,2,23,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3200479 : List Entry := [⟨2,7,4,10243065829421⟩,⟨3,11,6,10243065829291⟩,⟨11,9,5,10243065829393⟩,⟨27,15,10,10243065825833⟩,⟨2,2,7,10243065829273⟩,⟨3,3,8,10243065829001⟩,⟨11,16,3,10243065828461⟩,⟨27,8,12,10243065808711⟩]
private theorem at3200479 : Packed 3200479 :=
  packed_of_table table3200479 (by decide +kernel) ⟨p10243065829421,p10243065829291,p10243065829393,p10243065825833,p10243065829273,p10243065829001,p10243065828461,p10243065808711,True.intro⟩ (by decide +kernel)

theorem span3200479 {m : ℕ} (lo : 3200479 ≤ m) (hi : m < 3200507) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200479
  · simpa only [same] using at3200479
  · exact False.elim (no_prime_in_gap (start:=3200480) (ds:=[2,3,2,11,2,5,2,3,2,337,2,7,2,3,2,5,2,547,2,3,2,41,2,521,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200507 : List Entry := [⟨2,2,4,10243245057041⟩,⟨3,11,9,10243245055807⟩,⟨11,3,8,10243245056617⟩,⟨27,9,7,10243245056873⟩,⟨2,7,10,10243245054013⟩,⟨3,17,6,10243245055391⟩,⟨11,5,12,10243245036319⟩,⟨27,13,3,10243245056839⟩]
private theorem at3200507 : Packed 3200507 :=
  packed_of_table table3200507 (by decide +kernel) ⟨p10243245057041,p10243245055807,p10243245056617,p10243245056873,p10243245054013,p10243245055391,p10243245036319,p10243245056839,True.intro⟩ (by decide +kernel)

theorem span3200507 {m : ℕ} (lo : 3200507 ≤ m) (hi : m < 3200543) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200507
  · simpa only [same] using at3200507
  · exact False.elim (no_prime_in_gap (start:=3200508) (ds:=[2,13,2,3,2,641,2,5,2,3,2,7,2,1789,2,3,2,5,2,11,2,3,2,19,2,7,2,3,2,37,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200543 : List Entry := [⟨2,11,8,10243475494321⟩,⟨3,9,2,10243475494817⟩,⟨11,10,3,10243475494801⟩,⟨27,12,4,10243475494723⟩,⟨2,7,10,10243475491813⟩,⟨3,13,9,10243475493463⟩,⟨11,15,7,10243475494081⟩,⟨27,18,5,10243475492267⟩]
private theorem at3200543 : Packed 3200543 :=
  packed_of_table table3200543 (by decide +kernel) ⟨p10243475494321,p10243475494817,p10243475494801,p10243475494723,p10243475491813,p10243475493463,p10243475494081,p10243475492267,True.intro⟩ (by decide +kernel)

theorem span3200543 {m : ℕ} (lo : 3200543 ≤ m) (hi : m < 3200551) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200543
  · simpa only [same] using at3200543
  · exact False.elim (no_prime_in_gap (start:=3200544) (ds:=[2,5,2,3,2,11,2]) (by decide +kernel) (by omega) hi prime)

private def table3200551 : List Entry := [⟨2,10,5,10243526703523⟩,⟨3,9,2,10243526703569⟩,⟨11,15,4,10243526702993⟩,⟨27,7,9,10243526702459⟩,⟨2,2,7,10243526703433⟩,⟨3,11,3,10243526703511⟩,⟨11,17,6,10243526701951⟩,⟨27,18,10,10243526698019⟩]
private theorem at3200551 : Packed 3200551 :=
  packed_of_table table3200551 (by decide +kernel) ⟨p10243526703523,p10243526703569,p10243526702993,p10243526702459,p10243526703433,p10243526703511,p10243526701951,p10243526698019,True.intro⟩ (by decide +kernel)

theorem span3200551 {m : ℕ} (lo : 3200551 ≤ m) (hi : m < 3200557) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200551
  · simpa only [same] using at3200551
  · exact False.elim (no_prime_in_gap (start:=3200552) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3200557 : List Entry := [⟨2,10,5,10243565110171⟩,⟨3,15,7,10243565109473⟩,⟨11,16,6,10243565109209⟩,⟨27,13,3,10243565110039⟩,⟨2,4,11,10243565102327⟩,⟨3,5,9,10243565109091⟩,⟨11,9,10,10243565107201⟩,⟨27,12,8,10243565109691⟩]
private theorem at3200557 : Packed 3200557 :=
  packed_of_table table3200557 (by decide +kernel) ⟨p10243565110171,p10243565109473,p10243565109209,p10243565110039,p10243565102327,p10243565109091,p10243565107201,p10243565109691,True.intro⟩ (by decide +kernel)

theorem span3200557 {m : ℕ} (lo : 3200557 ≤ m) (hi : m < 3200579) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200557
  · simpa only [same] using at3200557
  · exact False.elim (no_prime_in_gap (start:=3200558) (ds:=[2,3,2,7,2,83,2,3,2,109,2,19,2,3,2,17,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3200579 : List Entry := [⟨2,11,8,10243705934713⟩,⟨3,21,4,10243705924289⟩,⟨11,12,2,10243705935107⟩,⟨27,10,6,10243705935149⟩,⟨2,16,10,10243705931231⟩,⟨3,27,5,10243705738801⟩,⟨11,18,11,10243705924747⟩,⟨27,14,3,10243705934887⟩]
private theorem at3200579 : Packed 3200579 :=
  packed_of_table table3200579 (by decide +kernel) ⟨p10243705934713,p10243705924289,p10243705935107,p10243705935149,p10243705931231,p10243705738801,p10243705924747,p10243705934887,True.intro⟩ (by decide +kernel)

theorem span3200579 {m : ℕ} (lo : 3200579 ≤ m) (hi : m < 3200581) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200579
  · simpa only [same] using at3200579
  · exact False.elim (no_prime_in_gap (start:=3200580) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3200581 : List Entry := [⟨2,4,2,10243718737559⟩,⟨3,14,3,10243718737183⟩,⟨11,9,11,10243718729617⟩,⟨27,18,10,10243718731979⟩,⟨2,17,14,10243718593837⟩,⟨3,11,9,10243718736319⟩,⟨11,24,5,10243718691179⟩,⟨27,8,12,10243718716831⟩]
private theorem at3200581 : Packed 3200581 :=
  packed_of_table table3200581 (by decide +kernel) ⟨p10243718737559,p10243718737183,p10243718729617,p10243718731979,p10243718593837,p10243718736319,p10243718691179,p10243718716831,True.intro⟩ (by decide +kernel)

theorem span3200581 {m : ℕ} (lo : 3200581 ≤ m) (hi : m < 3200597) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3200581
  · simpa only [same] using at3200581
  · exact False.elim (no_prime_in_gap (start:=3200582) (ds:=[2,3,2,5,2,13,2,3,2,1223,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3202000
