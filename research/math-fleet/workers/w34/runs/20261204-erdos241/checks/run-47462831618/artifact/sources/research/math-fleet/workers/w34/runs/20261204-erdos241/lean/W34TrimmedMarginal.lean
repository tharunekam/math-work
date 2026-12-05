import W34R4Interval

/-! # Two cutoffs for the exact B3 four-term marginals -/

open scoped BigOperators

namespace W34TrimmedMarginal

open W34R4Interval W34Signed

def tails (x L U : ℝ) : ℝ := max (x - U) 0 + max (L - x) 0

theorem weighted_excess {u w K : ℝ} (hw : 0 ≤ w) (hk : w ≤ K) :
    u * w ≤ K * max u 0 := by
  calc
    u * w ≤ max u 0 * w := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
    _ ≤ max u 0 * K := mul_le_mul_of_nonneg_left hk (le_max_right _ _)
    _ = K * max u 0 := mul_comm _ _

theorem weighted_cutoffs {ι : Type*} (A : Finset ι) (x f g : ι → ℝ) (L U K R : ℝ)
    (hf : ∀ i ∈ A, 0 ≤ f i ∧ f i ≤ K) (hg : ∀ i ∈ A, 0 ≤ g i ∧ g i ≤ K)
    (hF : ∑ i ∈ A, f i = R) (hG : ∑ i ∈ A, g i = R) :
    (∑ i ∈ A, x i * f i) - (∑ i ∈ A, x i * g i) ≤
      (U - L) * R + K * ∑ i ∈ A, tails (x i) L U := by
  have hp (i : ι) (hi : i ∈ A) :
      x i * f i - x i * g i ≤ U * f i - L * g i + K * tails (x i) L U := by
    have h1 := weighted_excess (u := x i - U) (hf i hi).1 (hf i hi).2
    have h2 := weighted_excess (u := L - x i) (hg i hi).1 (hg i hi).2
    unfold tails
    linarith only [h1,h2]
  have h := Finset.sum_le_sum hp
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hF, hG] at h
  linarith only [h]

theorem abs_weighted_cutoffs {ι : Type*} (A : Finset ι) (x f g : ι → ℝ) (L U K R : ℝ)
    (hf : ∀ i ∈ A, 0 ≤ f i ∧ f i ≤ K) (hg : ∀ i ∈ A, 0 ≤ g i ∧ g i ≤ K)
    (hF : ∑ i ∈ A, f i = R) (hG : ∑ i ∈ A, g i = R) :
    |(∑ i ∈ A, x i * f i) - (∑ i ∈ A, x i * g i)| ≤
      (U - L) * R + K * ∑ i ∈ A, tails (x i) L U := by
  have h := weighted_cutoffs A x g f L U K R hg hf hG hF
  exact abs_le.mpr ⟨by linarith only [h], weighted_cutoffs A x f g L U K R hf hg hF hG⟩

theorem r4_cutoffs {A : Finset ℕ} (hb : IsB3 A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A) (L U : ℝ) :
    |(t : ℝ)| * (r4 A t : ℝ) ≤
      2 * ((U-L)*(r4 A t : ℝ) + 2 * ∑ i ∈ A, tails (i : ℝ) L U) := by
  have hf (i : ℕ) (hi : i ∈ A) : 0 ≤ (alpha A t i : ℝ) ∧ (alpha A t i : ℝ) ≤ 2 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast alpha_le_two hb ht hi⟩
  have hg (i : ℕ) (hi : i ∈ A) : 0 ≤ (beta A t i : ℝ) ∧ (beta A t i : ℝ) ≤ 2 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast beta_le_two hb ht hi⟩
  have hF : (∑ i ∈ A, (alpha A t i : ℝ)) = (r4 A t : ℝ) := by exact_mod_cast alpha_sum A t
  have hG : (∑ i ∈ A, (beta A t i : ℝ)) = (r4 A t : ℝ) := by exact_mod_cast beta_sum A t
  have h := abs_weighted_cutoffs A (fun i => (i : ℝ)) _ _ L U 2 _ hf hg hF hG
  calc
    |(t : ℝ)| * (r4 A t : ℝ) = |(t : ℝ) * (r4 A t : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (r4 A t:ℝ) from Nat.cast_nonneg _)]
    _ = _ := by rw [marginal_moment_identity,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

theorem normalized_r4_cutoffs {A : Finset ℕ} (hb : IsB3 A) {t : ℤ}
    (ht : t ∉ W34Difference.differenceSet A) {m N p r e : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hp : (r4 A t : ℝ) = 2*m*p)
    (hr : |(t : ℝ)| = N*r)
    (hprofile : (∑ i ∈ A, tails (i : ℝ) (N*p) (N*(1-p))) ≤ m*N*(p^2+e)) :
    r*p ≤ 2*(p*(1-p)+e) := by
  have h := r4_cutoffs hb ht (N*p) (N*(1-p))
  rw [hr,hp] at h
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hm) hN)).mp
  nlinarith only [h,hprofile]

theorem tent_error {p r e : ℝ} (he : 0 ≤ e)
    (h : r*p ≤ 2*(p*(1-p)+e)) :
    p ≤ max (1-r/2) 0 + Real.sqrt e := by
  by_contra! hn
  have hs := Real.sqrt_nonneg e
  have hmax := le_max_left (1-r/2) 0
  have hzero := le_max_right (1-r/2) 0
  have hdiff : Real.sqrt e < p - (1-r/2) := by linarith
  have hsp : Real.sqrt e < p := by linarith
  have hprod := mul_lt_mul_of_pos_right hdiff (lt_of_le_of_lt hs hsp)
  have hsprod := mul_le_mul_of_nonneg_left hsp.le hs
  nlinarith only [hprod,hsprod,h,Real.sq_sqrt he]

theorem near_tent_error {p r e : ℝ} (he : 0 ≤ e) (hr : r ≤ 10/7)
    (h : r*p ≤ 2*(p*(1-p)+e)) : p ≤ 1 - r/2 + (7/2)*e := by
  by_contra! hn
  have hp : 2/7 < p := by linarith only [hn,hr,he]
  have hdiff : 0 < p - (1-r/2) := by linarith only [hn,he]
  nlinarith only [h,hn,mul_lt_mul_of_pos_right hp hdiff]

theorem far_tent_error {e : ℝ} (he : 0 ≤ e) : Real.sqrt e - 27/343 ≤ (7/2)*e := by
  nlinarith only [sq_nonneg (Real.sqrt e-1/7),Real.sq_sqrt he]

end W34TrimmedMarginal
