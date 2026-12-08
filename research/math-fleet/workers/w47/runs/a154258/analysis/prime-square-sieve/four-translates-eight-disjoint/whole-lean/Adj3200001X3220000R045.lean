import AdjacentEightKernel
import Adj3200001X3220000P241
import Adj3200001X3220000P242

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3206633 : List Entry := [⟨2,11,8,10282495196161⟩,⟨3,15,7,10282495195913⟩,⟨11,2,9,10282495195543⟩,⟨27,13,6,10282495196419⟩,⟨2,7,13,10282495142389⟩,⟨3,19,3,10282495192507⟩,⟨11,24,5,10282495150307⟩,⟨27,18,2,10282495194131⟩]
private theorem at3206633 : Packed 3206633 :=
  packed_of_table table3206633 (by decide +kernel) ⟨p10282495196161,p10282495195913,p10282495195543,p10282495196419,p10282495142389,p10282495192507,p10282495150307,p10282495194131,True.intro⟩ (by decide +kernel)

theorem span3206633 {m : ℕ} (lo : 3206633 ≤ m) (hi : m < 3206653) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206633
  · simpa only [same] using at3206633
  · exact False.elim (no_prime_in_gap (start:=3206634) (ds:=[2,5,2,3,2,43,2,643,2,3,2,5,2,859,2,3,2,7,2]) (by decide +kernel) (by omega) hi prime)

private def table3206653 : List Entry := [⟨2,10,10,10282623459331⟩,⟨3,5,3,10282623462403⟩,⟨11,7,6,10282623462343⟩,⟨27,12,4,10282623462283⟩,⟨2,4,11,10282623454487⟩,⟨3,6,8,10282623461963⟩,⟨11,18,5,10282623459811⟩,⟨27,17,9,10282623459683⟩]
private theorem at3206653 : Packed 3206653 :=
  packed_of_table table3206653 (by decide +kernel) ⟨p10282623459331,p10282623462403,p10282623462343,p10282623462283,p10282623454487,p10282623461963,p10282623459811,p10282623459683,True.intro⟩ (by decide +kernel)

theorem span3206653 {m : ℕ} (lo : 3206653 ≤ m) (hi : m < 3206677) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206653
  · simpa only [same] using at3206653
  · exact False.elim (no_prime_in_gap (start:=3206654) (ds:=[2,3,2,1759,2,17,2,3,2,239,2,5,2,3,2,47,2,13,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3206677 : List Entry := [⟨2,11,4,10282777382233⟩,⟨3,6,5,10282777382299⟩,⟨11,7,6,10282777382263⟩,⟨27,3,8,10282777381913⟩,⟨2,8,14,10282777240181⟩,⟨3,14,3,10282777381951⟩,⟨11,24,13,10282777281683⟩,⟨27,15,10,10282777378721⟩]
private theorem at3206677 : Packed 3206677 :=
  packed_of_table table3206677 (by decide +kernel) ⟨p10282777382233,p10282777382299,p10282777382263,p10282777381913,p10282777240181,p10282777381951,p10282777281683,p10282777378721,True.intro⟩ (by decide +kernel)

theorem span3206677 {m : ℕ} (lo : 3206677 ≤ m) (hi : m < 3206701) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206677
  · simpa only [same] using at3206677
  · exact False.elim (no_prime_in_gap (start:=3206678) (ds:=[2,3,2,373,2,23,2,3,2,11,2,79,2,3,2,7,2,5,2,3,2,103,2]) (by decide +kernel) (by omega) hi prime)

private def table3206701 : List Entry := [⟨2,2,7,10282931303233⟩,⟨3,6,4,10282931303387⟩,⟨11,7,9,10282931302243⟩,⟨27,15,2,10282931302817⟩,⟨2,17,5,10282931301781⟩,⟨3,11,3,10282931303311⟩,⟨11,9,11,10282931295457⟩,⟨27,21,8,10282931292041⟩]
private theorem at3206701 : Packed 3206701 :=
  packed_of_table table3206701 (by decide +kernel) ⟨p10282931303233,p10282931303387,p10282931302243,p10282931302817,p10282931301781,p10282931303311,p10282931295457,p10282931292041,True.intro⟩ (by decide +kernel)

theorem span3206701 {m : ℕ} (lo : 3206701 ≤ m) (hi : m < 3206711) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206701
  · simpa only [same] using at3206701
  · exact False.elim (no_prime_in_gap (start:=3206702) (ds:=[2,3,2,5,2,7,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206711 : List Entry := [⟨2,2,8,10282995437081⟩,⟨3,18,7,10282995434771⟩,⟨11,15,5,10282995436897⟩,⟨27,10,3,10282995437489⟩,⟨2,17,4,10282995435917⟩,⟨3,19,6,10282995433279⟩,⟨11,9,10,10282995434473⟩,⟨27,5,9,10282995436387⟩]
private theorem at3206711 : Packed 3206711 :=
  packed_of_table table3206711 (by decide +kernel) ⟨p10282995437081,p10282995434771,p10282995436897,p10282995437489,p10282995435917,p10282995433279,p10282995434473,p10282995436387,True.intro⟩ (by decide +kernel)

theorem span3206711 {m : ℕ} (lo : 3206711 ≤ m) (hi : m < 3206713) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206711
  · simpa only [same] using at3206711
  · exact False.elim (no_prime_in_gap (start:=3206712) (ds:=[2]) (by decide +kernel) (by omega) hi prime)

private def table3206713 : List Entry := [⟨2,7,8,10283008263917⟩,⟨3,18,2,10283008261787⟩,⟨11,15,7,10283008263601⟩,⟨27,13,9,10283008263007⟩,⟨2,17,5,10283008262749⟩,⟨3,5,12,10283008243631⟩,⟨11,16,6,10283008263329⟩,⟨27,3,10,10283008261369⟩]
private theorem at3206713 : Packed 3206713 :=
  packed_of_table table3206713 (by decide +kernel) ⟨p10283008263917,p10283008261787,p10283008263601,p10283008263007,p10283008262749,p10283008243631,p10283008263329,p10283008261369,True.intro⟩ (by decide +kernel)

theorem span3206713 {m : ℕ} (lo : 3206713 ≤ m) (hi : m < 3206717) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206713
  · simpa only [same] using at3206713
  · exact False.elim (no_prime_in_gap (start:=3206714) (ds:=[2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206717 : List Entry := [⟨2,5,4,10283033918077⟩,⟨3,11,3,10283033917999⟩,⟨11,12,5,10283033917931⟩,⟨27,22,6,10283033900341⟩,⟨2,7,11,10283033910157⟩,⟨3,18,10,10283033912483⟩,⟨11,24,7,10283033871563⟩,⟨27,4,12,10283033897377⟩]
private theorem at3206717 : Packed 3206717 :=
  packed_of_table table3206717 (by decide +kernel) ⟨p10283033918077,p10283033917999,p10283033917931,p10283033900341,p10283033910157,p10283033912483,p10283033871563,p10283033897377,True.intro⟩ (by decide +kernel)

theorem span3206717 {m : ℕ} (lo : 3206717 ≤ m) (hi : m < 3206741) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206717
  · simpa only [same] using at3206717
  · exact False.elim (no_prime_in_gap (start:=3206718) (ds:=[2,379,2,3,2,13,2,5,2,3,2,23,2,11,2,3,2,5,2,1609,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206741 : List Entry := [⟨2,2,5,10283187841057⟩,⟨3,6,7,10283187840907⟩,⟨11,15,4,10283187840473⟩,⟨27,22,12,10283187802661⟩,⟨2,10,2,10283187841027⟩,⟨3,21,10,10283187827113⟩,⟨11,28,3,10283187523277⟩,⟨27,31,9,10283186493683⟩]
private theorem at3206741 : Packed 3206741 :=
  packed_of_table table3206741 (by decide +kernel) ⟨p10283187841057,p10283187840907,p10283187840473,p10283187802661,p10283187841027,p10283187827113,p10283187523277,p10283186493683,True.intro⟩ (by decide +kernel)

theorem span3206741 {m : ℕ} (lo : 3206741 ≤ m) (hi : m < 3206747) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206741
  · simpa only [same] using at3206741
  · exact False.elim (no_prime_in_gap (start:=3206742) (ds:=[2,271,2,3,2]) (by decide +kernel) (by omega) hi prime)

private def table3206747 : List Entry := [⟨2,10,4,10283226321947⟩,⟨3,18,7,10283226319259⟩,⟨11,17,6,10283226320359⟩,⟨27,13,3,10283226321799⟩,⟨2,16,2,10283226321023⟩,⟨3,6,11,10283226314083⟩,⟨11,5,12,10283226301279⟩,⟨27,11,9,10283226320791⟩]
private theorem at3206747 : Packed 3206747 :=
  packed_of_table table3206747 (by decide +kernel) ⟨p10283226321947,p10283226319259,p10283226320359,p10283226321799,p10283226321023,p10283226314083,p10283226301279,p10283226320791,True.intro⟩ (by decide +kernel)

theorem span3206747 {m : ℕ} (lo : 3206747 ≤ m) (hi : m < 3206767) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206747
  · simpa only [same] using at3206747
  · exact False.elim (no_prime_in_gap (start:=3206748) (ds:=[2,7,2,3,2,11,2,5,2,3,2,89,2,17,2,3,2,5,2]) (by decide +kernel) (by omega) hi prime)

private def table3206767 : List Entry := [⟨2,11,4,10283354592193⟩,⟨3,10,3,10283354592233⟩,⟨11,12,5,10283354592131⟩,⟨27,9,7,10283354592113⟩,⟨2,2,8,10283354591849⟩,⟨3,5,6,10283354592223⟩,⟨11,4,9,10283354591141⟩,⟨27,6,14,10283354450179⟩]
private theorem at3206767 : Packed 3206767 :=
  packed_of_table table3206767 (by decide +kernel) ⟨p10283354592193,p10283354592233,p10283354592131,p10283354592113,p10283354591849,p10283354592223,p10283354591141,p10283354450179,True.intro⟩ (by decide +kernel)

theorem span3206767 {m : ℕ} (lo : 3206767 ≤ m) (hi : m < 3206773) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3206767
  · simpa only [same] using at3206767
  · exact False.elim (no_prime_in_gap (start:=3206768) (ds:=[2,3,2,1453,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
