import Repeated41TailPrimeThresholdD20
import Repeated41TailMixedSupportD20
import Repeated41TailMixedScanD20

namespace Repeated41TailMixedRootOrderD20

open Repeated41Tail1913Structure Repeated41TailPrimeThresholdD20
open Repeated41TailMixedCofactorsD20 Repeated41TailRows

set_option maxRecDepth 32768
set_option exponentiation.threshold 7100000
set_option maxHeartbeats 2500000

private theorem split_order {m : ℕ} (hm : m ∣ 4 * (2657 * 2659)) :
    m ∣ 2 * (2657 * 2659) ∨ m ∣ 4 ∨ m = 4 * 2657 ∨ m = 4 * 2659 ∨ m = 4 * (2657 * 2659) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hm
  obtain ⟨c, e, hc, he, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  have hh := Nat.mem_divisors.mpr ⟨ha, by decide⟩
  rw [show (4 : ℕ).divisors = {1, 2, 4} by decide] at hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases (Nat.dvd_prime (by decide +kernel : Nat.Prime 2657)).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide +kernel : Nat.Prime 2659)).mp he with rfl | rfl <;>
    rcases hh with rfl | rfl | rfl <;> decide

private theorem order_facts {p d : ℕ} (hlarge : 15 < p) (factor : p ∣ 4 ^ d + 1) :
    orderOf (2 : ZMod p) ∣ 4 * d ∧ ¬ orderOf (2 : ZMod p) ∣ 2 * d ∧
    ¬ orderOf (2 : ZMod p) ∣ 4 := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h))
  have halfpow : (2 : ZMod p) ^ (2 * d) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) p).mpr factor
    push_cast at h
    rw [pow_mul, show (2 : ZMod p)^2 = 4 by norm_num]
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨?_, ?_, ?_⟩
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [show 4 * d = (2*d)*2 by omega, pow_mul, halfpow]
    norm_num
  · intro h
    have heq := halfpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h)
    exact htwo (by linear_combination -heq)
  · intro h
    have hfour := orderOf_dvd_iff_pow_eq_one.mp h
    have hz : (15 : ZMod p) = 0 := by linear_combination hfour
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 15) hlarge
      ((ZMod.natCast_eq_zero_iff 15 p).mp (by simpa only [Nat.cast_ofNat] using hz))

private theorem root_of_order {p d : ℕ} (prime : p.Prime) (pos : 0 < d)
    (order : orderOf (2 : ZMod p) = 4 * d) : p ∣ 4 ^ d + 1 := by
  let : Fact p.Prime := ⟨prime⟩
  have four : (2 : ZMod p) ^ (4 * d) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (order ▸ dvd_refl _)
  have square : ((2 : ZMod p) ^ (2 * d)) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * d * 2 = 4 * d by omega]
    exact four
  have notone : (2 : ZMod p) ^ (2 * d) ≠ 1 := by
    intro h
    have q := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [order] at q
    have := Nat.le_of_dvd (by omega : 0 < 2*d) q
    omega
  have hn := (sq_eq_one_iff.mp square).resolve_left notone
  rw [pow_mul, show (2 : ZMod p)^2 = 4 by norm_num] at hn
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hn]
  simp

/-- An inherited root belongs to a small component; every other large prime has full order. -/
theorem mixed_root_or_full_order {p : ℕ} (prime : p.Prime) (hlarge : 15 < p)
    (factor : p ∣ 4 ^ index + 1) :
    p ∣ 4 ^ 2657 + 1 ∨ p ∣ 4 ^ 2659 + 1 ∨ orderOf (2 : ZMod p) = 4 * index := by
  obtain ⟨bound, half, four⟩ := order_facts hlarge factor
  rcases split_order bound with ha | hb | hc | he | both
  · exact False.elim (half ha)
  · exact False.elim (four hb)
  · exact Or.inl (root_of_order prime (by decide) hc)
  · exact Or.inr (Or.inl (root_of_order prime (by decide) he))
  · exact Or.inr (Or.inr both)

/-- A primitive prime factor is 1 modulo four times the full product index. -/
theorem mixed_root_or_progression {p : ℕ} (prime : p.Prime) (hlarge : 15 < p)
    (factor : p ∣ 4 ^ index + 1) :
    p ∣ 4 ^ 2657 + 1 ∨ p ∣ 4 ^ 2659 + 1 ∨ 4 * index ∣ p - 1 := by
  rcases mixed_root_or_full_order prime hlarge factor with a | b | full
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · right; right
    let : Fact p.Prime := ⟨prime⟩
    rw [← full]
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply ZMod.pow_card_sub_one_eq_one
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h))

theorem primitive_lower_bound {p : ℕ} (prime : p.Prime) (hlarge : 15 < p)
    (factor : p ∣ 4 ^ index + 1) (left : ¬ p ∣ 4 ^ 2657 + 1) (right : ¬ p ∣ 4 ^ 2659 + 1) :
    14158185853 ≤ p := by
  rcases mixed_root_or_progression prime hlarge factor with a | b | full
  · exact False.elim (left a)
  · exact False.elim (right b)
  · obtain ⟨k, hk⟩ := full
    change p - 1 = 28259852 * k at hk
    have pk : p = 28259852 * k + 1 := by omega
    have positive : 1 ≤ k := by omega
    have large : 501 ≤ k := by
      by_contra! small
      apply Repeated41TailMixedScanD20.no_small_step positive (by omega)
      rw [show 4 * (2657 * 2659) * k + 1 = p from pk.symm]
      exact factor
    omega

private theorem mixed_small_gcd : Nat.gcd (4 ^ index + 1) (Nat.factorial 15) = 5 := by decide +kernel

/-- Ten distinct supported primes each exceed three billion. -/
theorem ten_large {u : ℕ} {ordinary : ℕ → Prop} (laws : Laws u ordinary)
    (h57 : 2657 ∣ u) (h59 : 2659 ∣ u) :
    ∃ S : Finset ℕ, 10 ≤ S.card ∧ ∀ p ∈ S,
      p.Prime ∧ p ∉ anchors ∧ ordinary p ∧ p ∣ 4 ^ index + 1 ∧ 3188431885 ≤ p := by
  obtain ⟨S, card, members⟩ := Repeated41TailMixedSupportD20.ten_ordinary laws h57 h59
  refine ⟨S, card, ?_⟩
  intro p hp
  obtain ⟨prime, outside, factor, ho⟩ := members p hp
  have notfive : p ≠ 5 := fun he => outside (he ▸ (by decide : 5 ∈ anchors))
  have large : 15 < p := by
    by_contra! small
    have h := Nat.dvd_gcd factor (Nat.dvd_factorial prime.pos small)
    rw [mixed_small_gcd] at h
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).elim prime.ne_one notfive
  refine ⟨prime, outside, ho, factor, ?_⟩
  by_cases inheritedL : p ∣ 4 ^ 2657 + 1
  · exact ordinary_lower_bound laws 2657 p (Or.inl rfl) prime large ho inheritedL
  by_cases inheritedR : p ∣ 4 ^ 2659 + 1
  · exact (by decide : 3188431885 ≤ 12 * 2659 * 100001 + 1).trans
      (ordinary_lower_bound laws 2659 p (Or.inr rfl) prime large ho inheritedR)
  exact (by decide : 3188431885 ≤ 14158185853).trans (primitive_lower_bound prime large factor inheritedL inheritedR)

#print axioms mixed_root_or_full_order
#print axioms mixed_root_or_progression
#print axioms primitive_lower_bound
#print axioms ten_large
end Repeated41TailMixedRootOrderD20
