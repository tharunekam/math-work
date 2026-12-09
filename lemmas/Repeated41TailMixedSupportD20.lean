import Repeated41TailWingPrimeSupportD20
import Repeated41TailMixedCofactorsD20

namespace Repeated41TailMixedSupportD20

set_option exponentiation.threshold 7100000
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open Repeated41TailWingArithmeticD20 Repeated41TailWingPrimeSupportD20
open Repeated41TailMixedCofactorsD20 Repeated41Tail1913Structure Repeated41TailRows

private theorem five_factors {a b c : ℕ} (ha : Witness a) (hb : Witness b)
    (hc : 1 < c) (hab : a.Coprime b) (habc : (a*b).Coprime c) :
    5 ≤ ((a*b)*c).primeFactors.card := by
  have largeA := Finset.one_lt_card_iff_nontrivial.mpr (multiple_prime_factors ha)
  have largeB := Finset.one_lt_card_iff_nontrivial.mpr (multiple_prime_factors hb)
  have member : c.minFac ∈ c.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
  have largeC := Finset.card_pos.mpr ⟨_, member⟩
  rw [habc.primeFactors_mul, Finset.card_union_of_disjoint habc.disjoint_primeFactors,
    hab.primeFactors_mul, Finset.card_union_of_disjoint hab.disjoint_primeFactors]
  omega

private def leftPart := baseLeft * newLeft
private def rightPart := baseRight * newRight

private theorem separate {x y e : ℕ} (hf : y - 5*x = 2^e) (ho : (5*x) % 2 = 1) :
    Disjoint x.primeFactors y.primeFactors := by
  apply Finset.disjoint_left.mpr
  intro p hx hy
  have prime := Nat.prime_of_mem_primeFactors hx
  have dl : p ∣ 5*x := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hx) 5
  have dp : p ∣ 2^e := hf ▸ Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hy) dl
  rcases (Nat.dvd_prime Nat.prime_two).mp (prime.dvd_of_dvd_pow dp) with one | two
  · exact prime.ne_one one
  · subst p
    rw [Nat.mod_eq_zero_of_dvd dl] at ho
    contradiction

private theorem separateParts : Disjoint leftPart.primeFactors rightPart.primeFactors := by
  apply separate (e := 3532483)
  · change baseRight*newRight - 5*(baseLeft*newLeft) = _
    rw [divisions.1, divisions.2]
    exact cross_wings.1
  · change (5*(baseLeft*newLeft)) % 2 = 1
    rw [divisions.1]
    exact cross_wings.2.1

set_option exponentiation.threshold 7100000 in
private theorem anchor_free :
    anchors.all (fun q => decide (leftPart % q ≠ 0 ∧ rightPart % q ≠ 0)) = true := by
  decide +kernel

/-- Coexistence of the two residual indices forces at least ten distinct ordinary
prime divisors outside the anchors in the same binary component. -/
theorem ten_ordinary {ordinary : ℕ → Prop} {u : ℕ} (L : Laws u ordinary)
    (hd : 2657 ∣ u) (he : 2659 ∣ u) :
    ∃ S : Finset ℕ, 10 ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ p ∉ anchors ∧ p ∣ 4^index+1 ∧ ordinary p := by
  have hi : index ∣ u := (by decide : Nat.Coprime 2657 2659).mul_dvd_of_dvd_of_dvd hd he
  obtain ⟨lgt, rgt, lold, rold, lnew, rnew⟩ := primitive_parts
  have a := five_factors witness_right2657 witness_left2659 lgt lold lnew
  have b := five_factors witness_left2657 witness_right2659 rgt rold rnew
  change 5 ≤ leftPart.primeFactors.card at a
  change 5 ≤ rightPart.primeFactors.card at b
  refine ⟨leftPart.primeFactors ∪ rightPart.primeFactors, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint separateParts]
    omega
  · intro p hp
    have binary : 5 * (leftPart * rightPart) = 4^index + 1 := by
      change 5 * ((baseLeft*newLeft) * (baseRight*newRight)) = _
      rw [← Nat.mul_assoc 5, divisions.1, divisions.2]
      exact cross_wings.2.2.2
    have pl : leftPart ∣ 4^index + 1 := ⟨5*rightPart, by rw [← binary]; ac_rfl⟩
    have pr : rightPart ∣ 4^index + 1 := ⟨5*leftPart, by rw [← binary]; ac_rfl⟩
    have ordinary_prime {n : ℕ} (mem : p ∈ n.primeFactors)
        (clean : ∀ q ∈ anchors, n % q ≠ 0) (div : n ∣ 4^index+1) :
        p.Prime ∧ p ∉ anchors ∧ p ∣ 4^index+1 ∧ ordinary p := by
      have prime := Nat.prime_of_mem_primeFactors mem
      have pd := Nat.dvd_of_mem_primeFactors mem
      have outside : p ∉ anchors := fun bad => clean p bad (Nat.mod_eq_zero_of_dvd pd)
      have factor := dvd_trans pd div
      exact ⟨prime, outside, factor, L.seed p ⟨⟨prime.two_le, fun _ h => (Nat.dvd_prime prime).mp h⟩, outside⟩
        (Repeated41TailOddMultiplier.lift factor hi L.odd)⟩
    rcases Finset.mem_union.mp hp with left | right
    · exact ordinary_prime left
        (fun q h => (of_decide_eq_true (List.all_eq_true.mp anchor_free q h)).1) pl
    · exact ordinary_prime right
        (fun q h => (of_decide_eq_true (List.all_eq_true.mp anchor_free q h)).2) pr

end Repeated41TailMixedSupportD20

#print axioms Repeated41TailMixedSupportD20.ten_ordinary
