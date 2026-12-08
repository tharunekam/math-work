import AdjacentEightKernel
import Adj3200001X3220000P295
import Adj3200001X3220000P296

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3216061 : List Entry := [⟨2,7,2,10343048355709⟩,⟨3,3,5,10343048355697⟩,⟨11,8,3,10343048355707⟩,⟨27,12,8,10343048355163⟩,⟨2,14,4,10343048355337⟩,⟨3,11,6,10343048355571⟩,⟨11,18,10,10343048350123⟩,⟨27,13,12,10343048334779⟩]
private theorem at3216061 : Packed 3216061 :=
  packed_of_table table3216061 (by decide +kernel) ⟨p10343048355709,p10343048355697,p10343048355707,p10343048355163,p10343048355337,p10343048355571,p10343048350123,p10343048334779,True.intro⟩ (by decide +kernel)

theorem span3216061 {m : ℕ} (lo : 3216061 ≤ m) (hi : m < 3216079) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216061
  · simpa only [same] using at3216061
  · exact False.elim (no_prime_in_gap (start:=3216062) (ds:=[2,3,2,5,2,23,2,3,2,29,2,7,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3216079 : List Entry := [⟨2,7,4,10343164134221⟩,⟨3,13,6,10343164133947⟩,⟨11,9,7,10343164134049⟩,⟨27,2,9,10343164133111⟩,⟨2,10,2,10343164134187⟩,⟨3,3,10,10343164131217⟩,⟨11,6,8,10343164133803⟩,⟨27,19,3,10343164130083⟩]
private theorem at3216079 : Packed 3216079 :=
  packed_of_table table3216079 (by decide +kernel) ⟨p10343164134221,p10343164133947,p10343164134049,p10343164133111,p10343164134187,p10343164131217,p10343164133803,p10343164130083,True.intro⟩ (by decide +kernel)

theorem span3216079 {m : ℕ} (lo : 3216079 ≤ m) (hi : m < 3216089) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216079
  · simpa only [same] using at3216079
  · exact False.elim (no_prime_in_gap (start:=3216080) (ds:=[2,3,2,13,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216089 : List Entry := [⟨2,20,11,10343228441237⟩,⟨3,11,3,10343228455831⟩,⟨11,3,8,10343228455489⟩,⟨27,2,6,10343228455883⟩,⟨2,25,10,10343228377873⟩,⟨3,21,5,10343228444953⟩,⟨11,4,9,10343228454773⟩,⟨27,15,2,10343228455337⟩]
private theorem at3216089 : Packed 3216089 :=
  packed_of_table table3216089 (by decide +kernel) ⟨p10343228441237,p10343228455831,p10343228455489,p10343228455883,p10343228377873,p10343228444953,p10343228454773,p10343228455337,True.intro⟩ (by decide +kernel)

theorem span3216089 {m : ℕ} (lo : 3216089 ≤ m) (hi : m < 3216091) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216089
  · simpa only [same] using at3216089
  · exact False.elim (no_prime_in_gap (start:=3216090) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3216091 : List Entry := [⟨2,10,4,10343241320219⟩,⟨3,6,10,10343241317251⟩,⟨11,12,7,10343241319979⟩,⟨27,18,11,10343241309803⟩,⟨2,20,13,10343241259229⟩,⟨3,19,9,10343241314947⟩,⟨11,15,2,10343241319681⟩,⟨27,21,5,10343241309337⟩]
private theorem at3216091 : Packed 3216091 :=
  packed_of_table table3216091 (by decide +kernel) ⟨p10343241320219,p10343241317251,p10343241319979,p10343241309803,p10343241259229,p10343241314947,p10343241319681,p10343241309337,True.intro⟩ (by decide +kernel)

theorem span3216091 {m : ℕ} (lo : 3216091 ≤ m) (hi : m < 3216107) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216091
  · simpa only [same] using at3216091
  · exact False.elim (no_prime_in_gap (start:=3216092) (ds:=[2,3,2,5,2,397,2,3,2,7,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216107 : List Entry := [⟨2,4,2,10343344235447⟩,⟨3,5,3,10343344235443⟩,⟨11,9,4,10343344235417⟩,⟨27,18,5,10343344232867⟩,⟨2,2,8,10343344235009⟩,⟨3,11,9,10343344234207⟩,⟨11,7,6,10343344235383⟩,⟨27,3,10,10343344232449⟩]
private theorem at3216107 : Packed 3216107 :=
  packed_of_table table3216107 (by decide +kernel) ⟨p10343344235447,p10343344235443,p10343344235417,p10343344232867,p10343344235009,p10343344234207,p10343344235383,p10343344232449,True.intro⟩ (by decide +kernel)

theorem span3216107 {m : ℕ} (lo : 3216107 ≤ m) (hi : m < 3216119) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216107
  · simpa only [same] using at3216107
  · exact False.elim (no_prime_in_gap (start:=3216108) (ds:=[2,13,2,3,2,23,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216119 : List Entry := [⟨2,10,2,10343421422107⟩,⟨3,13,6,10343421421867⟩,⟨11,18,4,10343421419579⟩,⟨27,15,7,10343421421409⟩,⟨2,7,11,10343421414229⟩,⟨3,2,9,10343421421007⟩,⟨11,9,10,10343421419113⟩,⟨27,21,8,10343421410801⟩]
private theorem at3216119 : Packed 3216119 :=
  packed_of_table table3216119 (by decide +kernel) ⟨p10343421422107,p10343421421867,p10343421419579,p10343421421409,p10343421414229,p10343421421007,p10343421419113,p10343421410801,True.intro⟩ (by decide +kernel)

theorem span3216119 {m : ℕ} (lo : 3216119 ≤ m) (hi : m < 3216121) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216119
  · simpa only [same] using at3216119
  · exact False.elim (no_prime_in_gap (start:=3216120) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3216121 : List Entry := [⟨2,8,7,10343434286453⟩,⟨3,11,6,10343434286491⟩,⟨11,18,10,10343434281043⟩,⟨27,15,5,10343434286033⟩,⟨2,26,2,10343434165249⟩,⟨3,21,4,10343434275689⟩,⟨11,20,3,10343434279883⟩,⟨27,5,9,10343434285507⟩]
private theorem at3216121 : Packed 3216121 :=
  packed_of_table table3216121 (by decide +kernel) ⟨p10343434286453,p10343434286491,p10343434281043,p10343434286033,p10343434165249,p10343434275689,p10343434279883,p10343434285507,True.intro⟩ (by decide +kernel)

theorem span3216121 {m : ℕ} (lo : 3216121 ≤ m) (hi : m < 3216127) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216121
  · simpa only [same] using at3216121
  · exact False.elim (no_prime_in_gap (start:=3216122) (ds:=[2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3216127 : List Entry := [⟨2,4,2,10343472880127⟩,⟨3,15,5,10343472879497⟩,⟨11,10,9,10343472878929⟩,⟨27,5,6,10343472880087⟩,⟨2,13,4,10343472879889⟩,⟨3,21,7,10343472869017⟩,⟨11,18,13,10343472823267⟩,⟨27,6,10,10343472877123⟩]
private theorem at3216127 : Packed 3216127 :=
  packed_of_table table3216127 (by decide +kernel) ⟨p10343472880127,p10343472879497,p10343472878929,p10343472880087,p10343472879889,p10343472869017,p10343472823267,p10343472877123,True.intro⟩ (by decide +kernel)

theorem span3216127 {m : ℕ} (lo : 3216127 ≤ m) (hi : m < 3216131) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216127
  · simpa only [same] using at3216127
  · exact False.elim (no_prime_in_gap (start:=3216128) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216131 : List Entry := [⟨2,8,5,10343498609117⟩,⟨3,14,3,10343498608783⟩,⟨11,10,6,10343498609053⟩,⟨27,7,9,10343498608019⟩,⟨2,20,11,10343498594477⟩,⟨3,6,10,10343498606131⟩,⟨11,9,7,10343498608969⟩,⟨27,21,2,10343498598241⟩]
private theorem at3216131 : Packed 3216131 :=
  packed_of_table table3216131 (by decide +kernel) ⟨p10343498609117,p10343498608783,p10343498609053,p10343498608019,p10343498594477,p10343498606131,p10343498608969,p10343498598241,True.intro⟩ (by decide +kernel)

theorem span3216131 {m : ℕ} (lo : 3216131 ≤ m) (hi : m < 3216137) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216131
  · simpa only [same] using at3216131
  · exact False.elim (no_prime_in_gap (start:=3216132) (ds:=[2,521,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3216137 : List Entry := [⟨2,10,4,10343537202707⟩,⟨3,18,2,10343537200187⟩,⟨11,15,7,10343537202001⟩,⟨27,5,6,10343537202727⟩,⟨2,14,8,10343537201953⟩,⟨3,3,11,10343537194849⟩,⟨11,20,3,10343537196011⟩,⟨27,11,9,10343537201551⟩]
private theorem at3216137 : Packed 3216137 :=
  packed_of_table table3216137 (by decide +kernel) ⟨p10343537202707,p10343537200187,p10343537202001,p10343537202727,p10343537201953,p10343537194849,p10343537196011,p10343537201551,True.intro⟩ (by decide +kernel)

theorem span3216137 {m : ℕ} (lo : 3216137 ≤ m) (hi : m < 3216139) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3216137
  · simpa only [same] using at3216137
  · exact False.elim (no_prime_in_gap (start:=3216138) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
