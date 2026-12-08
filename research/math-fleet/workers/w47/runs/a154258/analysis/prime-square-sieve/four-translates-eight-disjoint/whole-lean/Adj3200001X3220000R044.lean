import AdjacentEightKernel
import Adj3200001X3220000P240
import Adj3200001X3220000P241

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3206477 : List Entry := [⟨2,16,5,10281494750519⟩,⟨3,9,7,10281494751329⟩,⟨11,2,9,10281494750383⟩,⟨27,10,3,10281494751497⟩,⟨2,8,11,10281494743589⟩,⟨3,15,2,10281494750921⟩,⟨11,18,4,10281494748947⟩,⟨27,6,8,10281494751107⟩]
private theorem at3206477 : Packed 3206477 :=
  packed_of_table table3206477 (by decide +kernel) ⟨p10281494750519,p10281494751329,p10281494750383,p10281494751497,p10281494743589,p10281494750921,p10281494748947,p10281494751107,True.intro⟩ (by decide +kernel)

theorem span3206477 {m : ℕ} (lo : 3206477 ≤ m) (hi : m < 3206509) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206477
  · simpa only [same] using at3206477
  · exact False.elim (no_prime_in_gap (start:=3206478) (ds:=[2,367,2,3,2,7,2,5,2,3,2,11,2,281,2,3,2,5,2,7,2,3,2,29,2,1723,2,3,2,541,2]) (by decide +kernel) (by omega) hi prime)

private def table3206509 : List Entry := [⟨2,10,5,10281699967003⟩,⟨3,11,3,10281699966991⟩,⟨11,12,10,10281699963923⟩,⟨27,15,2,10281699966497⟩,⟨2,17,4,10281699965477⟩,⟨3,18,7,10281699964331⟩,⟨11,20,6,10281699960263⟩,⟨27,7,9,10281699965939⟩]
private theorem at3206509 : Packed 3206509 :=
  packed_of_table table3206509 (by decide +kernel) ⟨p10281699967003,p10281699966991,p10281699963923,p10281699966497,p10281699965477,p10281699964331,p10281699960263,p10281699965939,True.intro⟩ (by decide +kernel)

theorem span3206509 {m : ℕ} (lo : 3206509 ≤ m) (hi : m < 3206519) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206509
  · simpa only [same] using at3206509
  · exact False.elim (no_prime_in_gap (start:=3206510) (ds:=[2,3,2,523,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206519 : List Entry := [⟨2,10,2,10281764097307⟩,⟨3,6,4,10281764097347⟩,⟨11,9,7,10281764097169⟩,⟨27,13,6,10281764097091⟩,⟨2,11,8,10281764096833⟩,⟨3,14,3,10281764096983⟩,⟨11,17,9,10281764094619⟩,⟨27,3,10,10281764094361⟩]
private theorem at3206519 : Packed 3206519 :=
  packed_of_table table3206519 (by decide +kernel) ⟨p10281764097307,p10281764097347,p10281764097169,p10281764097091,p10281764096833,p10281764096983,p10281764094619,p10281764094361,True.intro⟩ (by decide +kernel)

theorem span3206519 {m : ℕ} (lo : 3206519 ≤ m) (hi : m < 3206537) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206519
  · simpa only [same] using at3206519
  · exact False.elim (no_prime_in_gap (start:=3206520) (ds:=[2,739,2,3,2,5,2,389,2,3,2,37,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206537 : List Entry := [⟨2,7,2,10281879532357⟩,⟨3,2,6,10281879532307⟩,⟨11,16,3,10281879531389⟩,⟨27,15,10,10281879528761⟩,⟨2,11,4,10281879532273⟩,⟨3,6,8,10281879531923⟩,⟨11,18,5,10281879529771⟩,⟨27,3,11,10281879524473⟩]
private theorem at3206537 : Packed 3206537 :=
  packed_of_table table3206537 (by decide +kernel) ⟨p10281879532357,p10281879532307,p10281879531389,p10281879528761,p10281879532273,p10281879531923,p10281879529771,p10281879524473,True.intro⟩ (by decide +kernel)

theorem span3206537 {m : ℕ} (lo : 3206537 ≤ m) (hi : m < 3206543) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206537
  · simpa only [same] using at3206537
  · exact False.elim (no_prime_in_gap (start:=3206538) (ds:=[2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206543 : List Entry := [⟨2,10,7,10281918010627⟩,⟨3,5,3,10281918010843⟩,⟨11,12,5,10281918010691⟩,⟨27,2,6,10281918010811⟩,⟨2,11,8,10281918010321⟩,⟨3,21,10,10281917996881⟩,⟨11,24,11,10281917956571⟩,⟨27,7,9,10281918009707⟩]
private theorem at3206543 : Packed 3206543 :=
  packed_of_table table3206543 (by decide +kernel) ⟨p10281918010627,p10281918010843,p10281918010691,p10281918010811,p10281918010321,p10281917996881,p10281917956571,p10281918009707,True.intro⟩ (by decide +kernel)

theorem span3206543 {m : ℕ} (lo : 3206543 ≤ m) (hi : m < 3206551) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206543
  · simpa only [same] using at3206543
  · exact False.elim (no_prime_in_gap (start:=3206544) (ds:=[2,5,2,3,2,617,2]) (by decide +kernel) (by omega) hi prime)

private def table3206551 : List Entry := [⟨2,2,5,10281969315577⟩,⟨3,15,11,10281969307073⟩,⟨11,10,9,10281969314401⟩,⟨27,7,6,10281969315551⟩,⟨2,16,13,10281969260327⟩,⟨3,21,10,10281969301633⟩,⟨11,17,3,10281969314011⟩,⟨27,11,12,10281969294803⟩]
private theorem at3206551 : Packed 3206551 :=
  packed_of_table table3206551 (by decide +kernel) ⟨p10281969315577,p10281969307073,p10281969314401,p10281969315551,p10281969260327,p10281969301633,p10281969314011,p10281969294803,True.intro⟩ (by decide +kernel)

theorem span3206551 {m : ℕ} (lo : 3206551 ≤ m) (hi : m < 3206561) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206551
  · simpa only [same] using at3206551
  · exact False.elim (no_prime_in_gap (start:=3206552) (ds:=[2,3,2,5,2,17,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206561 : List Entry := [⟨2,13,4,10282033446481⟩,⟨3,11,3,10282033446631⟩,⟨11,9,2,10282033446697⟩,⟨27,5,6,10282033446679⟩,⟨2,16,13,10282033391447⟩,⟨3,15,5,10282033446089⟩,⟨11,6,8,10282033446283⟩,⟨27,4,12,10282033426009⟩]
private theorem at3206561 : Packed 3206561 :=
  packed_of_table table3206561 (by decide +kernel) ⟨p10282033446481,p10282033446631,p10282033446697,p10282033446679,p10282033391447,p10282033446089,p10282033446283,p10282033426009,True.intro⟩ (by decide +kernel)

theorem span3206561 {m : ℕ} (lo : 3206561 ≤ m) (hi : m < 3206563) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206561
  · simpa only [same] using at3206561
  · exact False.elim (no_prime_in_gap (start:=3206562) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3206563 : List Entry := [⟨2,4,5,10282046272943⟩,⟨3,5,6,10282046272903⟩,⟨11,15,8,10282046271929⟩,⟨27,19,9,10282046267659⟩,⟨2,11,4,10282046272873⟩,⟨3,18,2,10282046270387⟩,⟨11,12,10,10282046269811⟩,⟨27,6,11,10282046265067⟩]
private theorem at3206563 : Packed 3206563 :=
  packed_of_table table3206563 (by decide +kernel) ⟨p10282046272943,p10282046272903,p10282046271929,p10282046267659,p10282046272873,p10282046270387,p10282046269811,p10282046265067,True.intro⟩ (by decide +kernel)

theorem span3206563 {m : ℕ} (lo : 3206563 ≤ m) (hi : m < 3206579) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206563
  · simpa only [same] using at3206563
  · exact False.elim (no_prime_in_gap (start:=3206564) (ds:=[2,3,2,7,2,41,2,3,2,19,2,5,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206579 : List Entry := [⟨2,4,2,10282148883239⟩,⟨3,17,9,10282148880491⟩,⟨11,2,6,10282148883187⟩,⟨27,18,11,10282148872763⟩,⟨2,7,4,10282148883221⟩,⟨3,22,3,10282148865529⟩,⟨11,3,8,10282148882809⟩,⟨27,13,12,10282148862299⟩]
private theorem at3206579 : Packed 3206579 :=
  packed_of_table table3206579 (by decide +kernel) ⟨p10282148883239,p10282148880491,p10282148883187,p10282148872763,p10282148883221,p10282148865529,p10282148882809,p10282148862299,True.intro⟩ (by decide +kernel)

theorem span3206579 {m : ℕ} (lo : 3206579 ≤ m) (hi : m < 3206597) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206579
  · simpa only [same] using at3206579
  · exact False.elim (no_prime_in_gap (start:=3206580) (ds:=[2,7,2,3,2,5,2,61,2,3,2,17,2,13,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206597 : List Entry := [⟨2,5,4,10282264320397⟩,⟨3,21,7,10282264309297⟩,⟨11,10,9,10282264319209⟩,⟨27,15,5,10282264319801⟩,⟨2,23,2,10282264291753⟩,⟨3,14,12,10282264299299⟩,⟨11,17,6,10282264318759⟩,⟨27,19,3,10282264316251⟩]
private theorem at3206597 : Packed 3206597 :=
  packed_of_table table3206597 (by decide +kernel) ⟨p10282264320397,p10282264309297,p10282264319209,p10282264319801,p10282264291753,p10282264299299,p10282264318759,p10282264316251,True.intro⟩ (by decide +kernel)

theorem span3206597 {m : ℕ} (lo : 3206597 ≤ m) (hi : m < 3206633) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206597
  · simpa only [same] using at3206597
  · exact False.elim (no_prime_in_gap (start:=3206598) (ds:=[2,11,2,3,2,613,2,5,2,3,2,7,2,19,2,3,2,5,2,29,2,3,2,11,2,7,2,3,2,347,2,149,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
