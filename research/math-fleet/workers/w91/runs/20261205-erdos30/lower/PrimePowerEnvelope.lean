import PrimePowerIntervals
import Mathlib.Algebra.IsPrimePow

/-! An integral lower bound for the Sidon maximum at every positive length.
The product form measures the full interval in which a small maximum rules
out prime powers. -/

namespace W91.PrimePowerEnvelope

noncomputable abbrev capacity (N : ℕ) : ℕ :=
  Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/-- Above the square, the Bose construction gives q+1 marks. Below the
square, the modulus q²−1 makes the averaged inequality strictly better
than N ≤ q h(N), including at multiples of q. -/
theorem lower_envelope {q N : ℕ} (hq : IsPrimePow q) (hN : 0 < N) :
    min q (N/q)+1 ≤ capacity N := by
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let q := p^e
  have hqpos : 0 < q := pow_pos hp.pos _
  change min q (N/q)+1 ≤ capacity N
  by_cases habove : q^2 ≤ N
  · have hbase := W38.BoseChowlaField.primePower_square_lower p e hp (ne_of_gt he)
    have h := hbase.trans (W38.PrimePowerIntervals.max_interval_mono habove)
    have hm := min_le_left q (N/q)
    change q+1 ≤ capacity N at h
    omega
  · have hlt : N < q^2 := Nat.lt_of_not_ge habove
    have hwin := W38.PrimePowerIntervals.prime_power_window p e N hp (ne_of_gt he) hlt
    change q*N ≤ (q^2-1)*capacity N at hwin
    have hpos : 0 < capacity N := by
      by_contra! bad
      have hz : capacity N = 0 := by omega
      rw [hz,Nat.mul_zero] at hwin
      exact (not_le_of_gt (Nat.mul_pos hqpos hN)) hwin
    have strict : q*N < q*(q*capacity N) := calc
      _ ≤ (q^2-1)*capacity N := hwin
      _ < q^2*capacity N := Nat.mul_lt_mul_of_pos_right
        (Nat.sub_lt (pow_pos hqpos 2) (by decide)) hpos
      _ = _ := by ring
    have product : N < capacity N*q := by
      simpa only [Nat.mul_comm q (capacity N)] using Nat.lt_of_mul_lt_mul_left strict
    have quotient := (Nat.div_lt_iff_lt_mul hqpos).2 product
    exact (Nat.add_le_add_right (min_le_right q (N/q)) 1).trans quotient

/-- If h(N) ≤ H, a prime power cannot occur between H and floor(N/H).
The product condition also covers H=0 without division by H. -/
theorem excludes_product_interval {N H q : ℕ} (hN : 0<N) (hcap : capacity N ≤ H)
    (hlo : H ≤ q) (hhi : q*H ≤ N) : ¬ IsPrimePow q := by
  intro hq
  have hqpos : 0 < q := lt_of_lt_of_le (by decide : 0<2) hq.two_le
  have hdiv : H ≤ N/q := (Nat.le_div_iff_mul_le hqpos).2 (by simpa only [Nat.mul_comm H q] using hhi)
  have low := lower_envelope hq hN
  have ordered : H ≤ min q (N/q) := le_min hlo hdiv
  omega

/-- A deficit d at n² excludes orders from n−d through
n+d+floor(d²/(n−d)), with both endpoints included. -/
theorem excludes_square_deficit_band {n d q : ℕ} (hd : d<n)
    (hcap : capacity (n^2)+d ≤ n) (hlo : n-d ≤ q)
    (hhi : q ≤ n+d+d^2/(n-d)) : ¬ IsPrimePow q := by
  let t := n-d
  have back : n = t+d := by dsimp only [t]; omega
  have cap : capacity (n^2) ≤ t := by dsimp only [t]; omega
  have identity : (n+d)*t+d^2 = n^2 := by rw [back]; ring
  have top : (n+d+d^2/t)*t ≤ n^2 := by
    rw [Nat.add_mul]
    exact (Nat.add_le_add_left (Nat.div_mul_le_self (d^2) t) ((n+d)*t)).trans identity.le
  exact excludes_product_interval (pow_pos (by omega : 0<n) 2) cap hlo
    ((Nat.mul_le_mul_right t hhi).trans top)

end W91.PrimePowerEnvelope
