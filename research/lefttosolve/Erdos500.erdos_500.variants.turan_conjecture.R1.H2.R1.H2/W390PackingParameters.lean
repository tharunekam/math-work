import W390PackingDensity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

namespace W390Packing

open Filter

/-- Uniform parameters for a VC packing argument. Polynomially many rows suffice
because the probability of a pair collision decays exponentially in the sample size. -/
theorem uniform_parameters (k : ℕ) {r β : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hβ : 0 < β) :
    ∃ m q : ℕ, 0 < m ∧ k < q ∧ (∑ i ∈ Finset.range k, q.choose i) < m ∧
      (m : ℝ) ^ 2 * r ^ q < β := by
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one ((k + 1) * 2)
    (show |r| < 1 by rwa [abs_of_nonneg hr0])
  have ev : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ ((k + 1) * 2) * r ^ q < β :=
    hlim (Iio_mem_nhds hβ)
  obtain ⟨q, hdec, hkq⟩ := (ev.and (eventually_gt_atTop k)).exists
  have hq : 0 < q := by omega
  refine ⟨q ^ (k + 1), q, Nat.pow_pos hq, hkq, ?_, ?_⟩
  · calc
      (∑ i ∈ Finset.range k, q.choose i) ≤ ∑ _i ∈ Finset.range k, q ^ k := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Nat.choose_le_pow q i).trans (Nat.pow_le_pow_right hq (Finset.mem_range.mp hi).le)
      _ = k * q ^ k := by simp
      _ < q * q ^ k := Nat.mul_lt_mul_of_pos_right hkq (Nat.pow_pos hq)
      _ = q ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
  · simpa only [Nat.cast_pow, ← pow_mul] using hdec

/-- For Hamming separation of at least `η n`, more than half the ordered column
samples separate all `m` rows. The same `m,q` work for every host size. -/
theorem uniform_half_parameters (k : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ m q : ℕ, 0 < m ∧ k < q ∧ (∑ i ∈ Finset.range k, q.choose i) < m ∧
      ∀ n d : ℕ, 0 < n → d ≤ n → η * (n : ℝ) ≤ (d : ℝ) →
        2 * (m ^ 2 * (n - d) ^ q) < n ^ q := by
  obtain ⟨m, q, hm, hq, hsauer, hdec⟩ := uniform_parameters k (r := 1 - η)
    (β := 1 / 2) (by linarith) (by linarith) (by norm_num)
  refine ⟨m, q, hm, hq, hsauer, ?_⟩
  intro n d hn hd hdist
  have hdiff : ((n - d : ℕ) : ℝ) ≤ (1 - η) * (n : ℝ) := by
    rw [Nat.cast_sub hd]
    linarith
  have hp := pow_le_pow_left₀ (show 0 ≤ ((n - d : ℕ) : ℝ) by positivity) hdiff q
  have hhalf : (2 : ℝ) * ((m : ℝ) ^ 2 * (1 - η) ^ q) < 1 := by linarith
  have hreal : (2 : ℝ) * ((m : ℝ) ^ 2 * ((n - d : ℕ) : ℝ) ^ q) < (n : ℝ) ^ q := by
    calc
      _ ≤ 2 * ((m : ℝ) ^ 2 * ((1 - η) * (n : ℝ)) ^ q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (by norm_num)
      _ = (2 * ((m : ℝ) ^ 2 * (1 - η) ^ q)) * (n : ℝ) ^ q := by rw [mul_pow]; ring
      _ < _ := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hhalf
          (show (0 : ℝ) < (n : ℝ) ^ q by positivity)
  exact_mod_cast hreal

/-- Quantitative joint witness density for the uniform half-probability threshold. -/
theorem joint_half_density {N n : ℕ} (rows : Fin N → Finset (Fin n)) (d m q L : ℕ)
    (hun : ∀ C : Finset (Fin N), C.card < m → L ≤ (uncovered rows d C).card)
    (hhalf : 2 * (m ^ 2 * (n - d) ^ q) ≤ n ^ q) :
    L ^ m * n ^ q ≤ 2 * (witnessPairs rows d m q).card := by
  let K := n ^ q - m ^ 2 * (n - d) ^ q
  have hk : K + m ^ 2 * (n - d) ^ q ≤ n ^ q := by dsimp [K]; omega
  have hK : n ^ q ≤ 2 * K := by dsimp [K]; omega
  calc
    L ^ m * n ^ q ≤ L ^ m * (2 * K) := Nat.mul_le_mul_left _ hK
    _ = 2 * (L ^ m * K) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 2 (joint_sample_density rows d m q L K hun hk)

end W390Packing
