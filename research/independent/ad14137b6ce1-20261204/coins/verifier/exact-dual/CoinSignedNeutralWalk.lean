import Mathlib

namespace CoinSignedDual

def walk (b : ℕ → Bool) (a d : ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, if b i then a else a - d

def zeros (b : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, if b i then 0 else 1

theorem walk_closed (b : ℕ → Bool) (a d : ℤ) (n : ℕ) :
    walk b a d n = (n : ℤ)*a - d*zeros b n := by
  induction n with
  | zero => simp [walk, zeros]
  | succ n ih =>
    simp only [walk, zeros, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
    cases h : b n <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> linear_combination ih

def CutSigns (b : ℕ → Bool) (a d : ℤ) (n : ℕ) : Prop :=
  ∀ i < n, if b i then 0 ≤ walk b a d (i+1) else walk b a d (i+1) ≤ 0

theorem neutral_walk_band {b : ℕ → Bool} {a d : ℤ} {n : ℕ} (ha : 0 < a) (had : a < d)
    (hcut : CutSigns b a d n) (hend : walk b a d n = 0) {i : ℕ} (hi : i ≤ n) :
    -a ≤ walk b a d i ∧ walk b a d i ≤ d-a := by
  refine Nat.decreasingInduction (motive := fun j _ => -a ≤ walk b a d j ∧
    walk b a d j ≤ d-a) ?_ ?_ hi
  · intro j hj hnext
    have hstep : walk b a d (j+1) = walk b a d j + (if b j then a else a-d) := by
      simp [walk, Finset.sum_range_succ]
    have hsign := hcut j hj
    cases hc : b j <;> simp [hc] at hstep hsign <;> omega
  · rw [hend]
    omega

theorem neutral_length_dvd {b : ℕ → Bool} {a d : ℤ} {n : ℕ}
    (hc : IsCoprime d a) (hend : walk b a d n = 0) : d ∣ (n : ℤ) := by
  apply hc.dvd_of_dvd_mul_right
  refine ⟨zeros b n, ?_⟩
  rw [walk_closed] at hend
  omega

theorem neutral_multiple_zero {b : ℕ → Bool} {a d : ℤ} {n i : ℕ}
    (ha : 0 < a) (had : a < d) (hcut : CutSigns b a d n) (hend : walk b a d n = 0)
    (hi : i ≤ n) (hdi : d ∣ (i : ℤ)) : walk b a d i = 0 := by
  obtain ⟨k,hk⟩ := hdi
  have hdv : d ∣ walk b a d i := by
    refine ⟨k*a-zeros b i, ?_⟩
    rw [walk_closed, hk]
    ring
  obtain ⟨hl,hr⟩ := neutral_walk_band ha had hcut hend hi
  by_cases h0 : 0 ≤ walk b a d i
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt h0 (by omega) hdv
  · have hz : -(walk b a d i) = 0 :=
      Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) (dvd_neg.mpr hdv)
    omega

theorem neutral_block_zeros {b : ℕ → Bool} {a d : ℤ} {n j : ℕ}
    (ha : 0 < a) (had : a < d) (hcut : CutSigns b a d n) (hend : walk b a d n = 0)
    (hfit : j + d.toNat ≤ n) (hdj : d ∣ (j : ℤ)) :
    zeros b (j+d.toNat) - zeros b j = a := by
  have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hdend : d ∣ ((j + d.toNat : ℕ) : ℤ) := by
    push_cast
    rw [hcast]
    exact dvd_add hdj (dvd_refl d)
  have h0 := neutral_multiple_zero ha had hcut hend (by omega : j ≤ n) hdj
  have h1 := neutral_multiple_zero ha had hcut hend hfit hdend
  rw [walk_closed] at h0 h1
  push_cast at h1
  rw [hcast] at h1
  have hz : d * (zeros b (j+d.toNat) - zeros b j - a) = 0 := by
    linear_combination h0 - h1
  rcases mul_eq_zero.mp hz with h | h <;> omega

end CoinSignedDual

#print axioms CoinSignedDual.neutral_walk_band
#print axioms CoinSignedDual.neutral_length_dvd
#print axioms CoinSignedDual.neutral_multiple_zero
#print axioms CoinSignedDual.neutral_block_zeros
