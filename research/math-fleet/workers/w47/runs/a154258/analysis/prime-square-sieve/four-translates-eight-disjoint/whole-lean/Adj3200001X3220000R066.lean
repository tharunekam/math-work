import AdjacentEightKernel
import Adj3200001X3220000P259
import Adj3200001X3220000P260

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3209561 : List Entry := [⟨2,5,4,10301281812709⟩,⟨3,3,7,10301281812553⟩,⟨11,15,2,10301281812121⟩,⟨27,13,3,10301281812511⟩,⟨2,2,8,10301281812281⟩,⟨3,11,9,10301281811479⟩,⟨11,23,6,10301281784011⟩,⟨27,18,11,10301281802243⟩]
private theorem at3209561 : Packed 3209561 :=
  packed_of_table table3209561 (by decide +kernel) ⟨p10301281812709,p10301281812553,p10301281812121,p10301281812511,p10301281812281,p10301281811479,p10301281784011,p10301281802243,True.intro⟩ (by decide +kernel)

theorem span3209561 {m : ℕ} (lo : 3209561 ≤ m) (hi : m < 3209579) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209561
  · simpa only [same] using at3209561
  · exact False.elim (no_prime_in_gap (start:=3209562) (ds:=[2,7,2,3,2,1301,2,11,2,3,2,167,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209579 : List Entry := [⟨2,7,4,10301397357221⟩,⟨3,3,5,10301397357217⟩,⟨11,12,2,10301397357107⟩,⟨27,2,6,10301397357203⟩,⟨2,10,11,10301397349267⟩,⟨3,21,10,10301397343273⟩,⟨11,17,3,10301397355651⟩,⟨27,11,9,10301397356023⟩]
private theorem at3209579 : Packed 3209579 :=
  packed_of_table table3209579 (by decide +kernel) ⟨p10301397357221,p10301397357217,p10301397357107,p10301397357203,p10301397349267,p10301397343273,p10301397355651,p10301397356023,True.intro⟩ (by decide +kernel)

theorem span3209579 {m : ℕ} (lo : 3209579 ≤ m) (hi : m < 3209593) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209579
  · simpa only [same] using at3209579
  · exact False.elim (no_prime_in_gap (start:=3209580) (ds:=[2,23,2,3,2,5,2,827,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3209593 : List Entry := [⟨2,2,4,10301487225641⟩,⟨3,11,3,10301487225559⟩,⟨11,18,5,10301487223051⟩,⟨27,3,8,10301487225233⟩,⟨2,4,7,10301487225479⟩,⟨3,19,6,10301487221407⟩,⟨11,9,10,10301487222601⟩,⟨27,7,9,10301487224507⟩]
private theorem at3209593 : Packed 3209593 :=
  packed_of_table table3209593 (by decide +kernel) ⟨p10301487225641,p10301487225559,p10301487223051,p10301487225233,p10301487225479,p10301487221407,p10301487222601,p10301487224507,True.intro⟩ (by decide +kernel)

theorem span3209593 {m : ℕ} (lo : 3209593 ≤ m) (hi : m < 3209597) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209593
  · simpa only [same] using at3209593
  · exact False.elim (no_prime_in_gap (start:=3209594) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209597 : List Entry := [⟨2,13,4,10301512902169⟩,⟨3,9,5,10301512902353⟩,⟨11,6,8,10301512901971⟩,⟨27,11,6,10301512902283⟩,⟨2,17,2,10301512900813⟩,⟨3,14,9,10301512900879⟩,⟨11,16,3,10301512901429⟩,⟨27,4,12,10301512881697⟩]
private theorem at3209597 : Packed 3209597 :=
  packed_of_table table3209597 (by decide +kernel) ⟨p10301512902169,p10301512902353,p10301512901971,p10301512902283,p10301512900813,p10301512900879,p10301512901429,p10301512881697,True.intro⟩ (by decide +kernel)

theorem span3209597 {m : ℕ} (lo : 3209597 ≤ m) (hi : m < 3209611) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209597
  · simpa only [same] using at3209597
  · exact False.elim (no_prime_in_gap (start:=3209598) (ds:=[2,277,2,3,2,41,2,5,2,3,2,13,2]) (by decide +kernel) (by omega) hi prime)

private def table3209611 : List Entry := [⟨2,11,8,10301602770793⟩,⟨3,6,4,10301602771307⟩,⟨11,15,7,10301602770553⟩,⟨27,5,9,10301602770187⟩,⟨2,8,11,10301602763381⟩,⟨3,3,10,10301602768297⟩,⟨11,16,3,10301602770341⟩,⟨27,18,2,10301602768763⟩]
private theorem at3209611 : Packed 3209611 :=
  packed_of_table table3209611 (by decide +kernel) ⟨p10301602770793,p10301602771307,p10301602770553,p10301602770187,p10301602763381,p10301602768297,p10301602770341,p10301602768763,True.intro⟩ (by decide +kernel)

theorem span3209611 {m : ℕ} (lo : 3209611 ≤ m) (hi : m < 3209621) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209611
  · simpa only [same] using at3209611
  · exact False.elim (no_prime_in_gap (start:=3209612) (ds:=[2,3,2,5,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209621 : List Entry := [⟨2,10,2,10301666963587⟩,⟨3,13,3,10301666963407⟩,⟨11,9,7,10301666963449⟩,⟨27,6,8,10301666963219⟩,⟨2,2,11,10301666955721⟩,⟨3,14,12,10301666942531⟩,⟨11,12,10,10301666960483⟩,⟨27,11,9,10301666962423⟩]
private theorem at3209621 : Packed 3209621 :=
  packed_of_table table3209621 (by decide +kernel) ⟨p10301666963587,p10301666963407,p10301666963449,p10301666963219,p10301666955721,p10301666942531,p10301666960483,p10301666962423,True.intro⟩ (by decide +kernel)

theorem span3209621 {m : ℕ} (lo : 3209621 ≤ m) (hi : m < 3209623) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209621
  · simpa only [same] using at3209621
  · exact False.elim (no_prime_in_gap (start:=3209622) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3209623 : List Entry := [⟨2,2,4,10301679802121⟩,⟨3,5,3,10301679802123⟩,⟨11,9,5,10301679802081⟩,⟨27,13,6,10301679801859⟩,⟨2,8,2,10301679802109⟩,⟨3,15,10,10301679798497⟩,⟨11,12,7,10301679801827⟩,⟨27,3,8,10301679801713⟩]
private theorem at3209623 : Packed 3209623 :=
  packed_of_table table3209623 (by decide +kernel) ⟨p10301679802121,p10301679802123,p10301679802081,p10301679801859,p10301679802109,p10301679798497,p10301679801827,p10301679801713,True.intro⟩ (by decide +kernel)

theorem span3209623 {m : ℕ} (lo : 3209623 ≤ m) (hi : m < 3209641) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209623
  · simpa only [same] using at3209623
  · exact False.elim (no_prime_in_gap (start:=3209624) (ds:=[2,3,2,23,2,1009,2,3,2,7,2,5,2,3,2,37,2]) (by decide +kernel) (by omega) hi prime)

private def table3209641 : List Entry := [⟨2,8,10,10301795345837⟩,⟨3,21,4,10301795337929⟩,⟨11,2,6,10301795348827⟩,⟨27,15,2,10301795348297⟩,⟨2,4,13,10301795294591⟩,⟨3,22,12,10301795310437⟩,⟨11,12,11,10301795340827⟩,⟨27,5,9,10301795347747⟩]
private theorem at3209641 : Packed 3209641 :=
  packed_of_table table3209641 (by decide +kernel) ⟨p10301795345837,p10301795337929,p10301795348827,p10301795348297,p10301795294591,p10301795310437,p10301795340827,p10301795347747,True.intro⟩ (by decide +kernel)

theorem span3209641 {m : ℕ} (lo : 3209641 ≤ m) (hi : m < 3209653) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209641
  · simpa only [same] using at3209641
  · exact False.elim (no_prime_in_gap (start:=3209642) (ds:=[2,3,2,5,2,7,2,3,2,17,2]) (by decide +kernel) (by omega) hi prime)

private def table3209653 : List Entry := [⟨2,4,2,10301872380407⟩,⟨3,11,9,10301872379167⟩,⟨11,10,6,10301872380301⟩,⟨27,18,11,10301872369931⟩,⟨2,13,4,10301872380169⟩,⟨3,9,10,10301872377353⟩,⟨11,15,8,10301872379369⟩,⟨27,21,13,10301872315201⟩]
private theorem at3209653 : Packed 3209653 :=
  packed_of_table table3209653 (by decide +kernel) ⟨p10301872380407,p10301872379167,p10301872380301,p10301872369931,p10301872380169,p10301872377353,p10301872379369,p10301872315201,True.intro⟩ (by decide +kernel)

theorem span3209653 {m : ℕ} (lo : 3209653 ≤ m) (hi : m < 3209681) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209653
  · simpa only [same] using at3209653
  · exact False.elim (no_prime_in_gap (start:=3209654) (ds:=[2,3,2,11,2,59,2,3,2,563,2,5,2,3,2,173,2,127,2,3,2,5,2,47,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3209681 : List Entry := [⟨2,8,5,10302052121717⟩,⟨3,9,2,10302052121729⟩,⟨11,17,6,10302052120111⟩,⟨27,6,7,10302052121611⟩,⟨2,14,4,10302052121377⟩,⟨3,10,9,10302052120553⟩,⟨11,18,10,10302052116163⟩,⟨27,15,11,10302052113257⟩]
private theorem at3209681 : Packed 3209681 :=
  packed_of_table table3209681 (by decide +kernel) ⟨p10302052121717,p10302052121729,p10302052120111,p10302052121611,p10302052121377,p10302052120553,p10302052116163,p10302052113257,True.intro⟩ (by decide +kernel)

theorem span3209681 {m : ℕ} (lo : 3209681 ≤ m) (hi : m < 3209683) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3209681
  · simpa only [same] using at3209681
  · exact False.elim (no_prime_in_gap (start:=3209682) (ds:=[2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
