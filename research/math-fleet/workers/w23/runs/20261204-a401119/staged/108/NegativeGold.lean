import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.NegativeGoldField
import FleetResearch.W23.A401119.NegativeGoldAgreement
import FleetResearch.W23.A401119.NegativeGoldFactor
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_mersenne_dvd {t n : ℕ} (h : t ∣ n) : 2^t-1 ∣ 2^n-1 := by
  apply Nat.gcd_eq_left_iff_dvd.mp
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left_iff_dvd.mpr h]

end

section

open OMA.S_oeis_a401119

theorem negative_gold_three_step {t n d k : ℕ} (ht : 0 < t) (hn : 0 < n)
    (hdiv : 3*t∣n) (hd : d≠0) (hM : 2^n-1∣d+(2^k+1))
    (hk : k%(3*t)=t ∨ k%(3*t)=2*t) : 2^t+3 ≤ diffUnif n d := by
  let g:=2^(2*t)+2^t+1
  have hg : g ∣ 2^(3*t)-1 := by rw [cubic_norm_factorization];exact dvd_mul_left _ _
  have h0 : Nat.ModEq g (d+(2^k+1)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr ((hg.trans (subfield_mersenne_dvd hdiv)).trans hM)
  have hp : Nat.ModEq g (2^k) (2^(k%(3*t))) := by
    apply Nat.ModEq.of_dvd hg
    simpa only [Nat.ModEq,Nat.mul_one] using power_index_remainder (3*t) 1 k
  rcases hk with h|h
  · rw [h] at hp
    have hb : Nat.ModEq g (2^(2*t)+(2^t+1)) 0 := by
      apply Nat.modEq_zero_iff_dvd.mpr
      dsimp [g];rw [←Nat.add_assoc]
    have hD:=Nat.ModEq.add_right_cancel (hp.add_right 1) (h0.trans hb.symm)
    exact cubic_norm_agreement_gap ht hn hdiv hd hD
  · rw [h] at hp
    have hb : Nat.ModEq g (2^t+(2^(2*t)+1)) 0 := by
      apply Nat.modEq_zero_iff_dvd.mpr
      dsimp [g];rw [←Nat.add_assoc,Nat.add_comm (2^t) (2^(2*t))]
    have hD:=Nat.ModEq.add_right_cancel (hp.add_right 1) (h0.trans hb.symm)
    exact cubic_norm_agreement_gap ht hn hdiv hd hD

end

end MathFleet.W23.A401119
