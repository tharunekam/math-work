import Mathlib

/-! Local inequalities for the masked dyadic union bound. -/

namespace Erdos25Dyadic
open Finset

/-- The sum of reciprocals of any subset of a dyadic interval is at most one. -/
theorem harmonic_block {k : ℕ} (hk : 0 < k) (s : Finset ℕ)
    (hs : s ⊆ Ico k (2*k)) : (∑ n ∈ s, (1:ℝ)/n) ≤ 1 := by
  have hn : s.card ≤ k := by
    have h := card_le_card hs
    rw [Nat.card_Ico] at h
    omega
  calc
    _ ≤ ∑ _n ∈ s, (1:ℝ)/k := by
      apply sum_le_sum
      intro n hn
      have hkn : k ≤ n := (mem_Ico.mp (hs hn)).1
      exact one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hkn)
    _ = (s.card : ℝ)/k := by simp [div_eq_mul_inv,nsmul_eq_mul]
    _ ≤ 1 := (div_le_one (by exact_mod_cast hk)).2 (by exact_mod_cast hn)

/-- In a scaled half-open dyadic interval use its smallest present quotient. -/
theorem harmonic_divisor_row {Q d : ℕ} (hQ : 0 < Q) (hd : 0 < d)
    (s : Finset ℕ) (h : ∀ m ∈ s, Q ≤ d*m ∧ d*m < 2*Q) :
    (∑ n ∈ s, (1:ℝ)/n) ≤ 1 := by
  classical
  by_cases he : s.Nonempty
  · let k := s.min' he
    have hk : k ∈ s := s.min'_mem he
    have first := (h k hk).1
    have hkpos : 0 < k := by
      by_contra! hz
      have kz : k = 0 := by omega
      rw [kz, Nat.mul_zero] at first
      omega
    apply harmonic_block hkpos s
    intro n hn
    have hlt := (h n hn).2
    have hs : d*n < d*(2*k) := calc
      d*n < 2*Q := hlt
      _ ≤ 2*(d*k) := Nat.mul_le_mul_left 2 first
      _ = d*(2*k) := by ring
    exact mem_Ico.mpr ⟨s.min'_le n hn, Nat.lt_of_mul_lt_mul_left hs⟩
  · have hz : s = ∅ := not_nonempty_iff_eq_empty.mp he
    simp [hz]

/-- De Caen's weighted union bound before averaging over x.
The members of s are the events containing x, with arbitrary real weights. -/
theorem union_row {ι : Type*} (s : Finset ι) (w : ι → ℝ) (nonempty : s.Nonempty) :
    2*(∑ i ∈ s, w i) - (s.card : ℝ)*(∑ i ∈ s, (w i)^2) ≤ 1 := by
  let k : ℝ := s.card
  have hk : 0 < k := by
    change (0:ℝ) < (s.card:ℝ)
    exact_mod_cast card_pos.mpr nonempty
  have sumpos : 0 ≤ ∑ i ∈ s, (1-k*w i)^2 :=
    sum_nonneg (fun i _ => sq_nonneg _)
  have expand : ∑ i ∈ s, (1-k*w i)^2 =
      k - 2*k*(∑ i ∈ s, w i) + k^2*(∑ i ∈ s, (w i)^2) := by
    calc
      _ = ∑ i ∈ s, ((1:ℝ) - (2*k)*w i + k^2*(w i)^2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]; rfl
  rw [expand] at sumpos
  apply (mul_le_mul_iff_left₀ hk).mp
  change (2*(∑ i ∈ s, w i) - k*(∑ i ∈ s, (w i)^2))*k ≤ 1*k
  nlinarith only [sumpos]

#print axioms harmonic_divisor_row
#print axioms union_row
end Erdos25Dyadic
