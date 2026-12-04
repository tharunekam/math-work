import Mathlib

open scoped BigOperators

namespace MathFleet.W33.PositivePairCorrelation

variable {ι Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- A pair moment before division by the sample size. -/
def pairMoment (σ : ι → Ω → ℝ) (i j : ι) : ℝ :=
  ∑ x, σ i x * σ j x

/-- Cauchy–Schwarz for the sum of the observables indexed by an arbitrary finite subset. -/
theorem subset_mean_sq_le_gram
    (I : Finset ι) (σ : ι → Ω → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hmean : ∀ i ∈ I, b * (Fintype.card Ω : ℝ) ≤ ∑ x, σ i x) :
    (b * I.card) ^ 2 * (Fintype.card Ω : ℝ) ≤
      ∑ i ∈ I, ∑ j ∈ I, pairMoment σ i j := by
  classical
  let N : ℝ := Fintype.card Ω
  have hN : 0 < N := by
    have hnat : 0 < Fintype.card Ω := Fintype.card_pos
    change 0 < (Fintype.card Ω : ℝ)
    exact_mod_cast hnat
  have hμ : (b * I.card) * N ≤ ∑ x, ∑ i ∈ I, σ i x := by
    calc
      _ = ∑ _i ∈ I, b * N := by simp [nsmul_eq_mul] <;> ring
      _ ≤ ∑ i ∈ I, ∑ x, σ i x := Finset.sum_le_sum hmean
      _ = _ := Finset.sum_comm
  have h0 : 0 ≤ (b * I.card) * N := by positivity
  have hs := mul_self_le_mul_self h0 hμ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Ω => (1 : ℝ)) (fun x => ∑ i ∈ I, σ i x)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hcs
  have hGram : (∑ x, (∑ i ∈ I, σ i x) ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, pairMoment σ i j := by
    calc
      _ = ∑ x, ∑ i ∈ I, ∑ j ∈ I, σ i x * σ j x := by
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
  rw [← hGram]
  change (b * I.card) ^ 2 * N ≤ _
  by_contra! h
  have hbad := mul_pos hN (sub_pos.mpr h)
  change (∑ x, ∑ i ∈ I, σ i x) ^ 2 ≤ N * _ at hcs
  nlinarith only [hs, hcs, hbad]

/-- The diagonal contributes one copy of the sample size for each sign observable. -/
theorem sign_bias_sq_le_card_add_offDiagonal [DecidableEq ι]
    (I : Finset ι) (σ : ι → Ω → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hmean : ∀ i ∈ I, b * (Fintype.card Ω : ℝ) ≤ ∑ x, σ i x)
    (hsq : ∀ i ∈ I, ∀ x, σ i x ^ 2 = 1) :
    (b * I.card) ^ 2 * (Fintype.card Ω : ℝ) ≤
      I.card * (Fintype.card Ω : ℝ) +
        ∑ i ∈ I, ∑ j ∈ I, if i = j then 0 else pairMoment σ i j := by
  classical
  apply (subset_mean_sq_le_gram I σ hb hmean).trans_eq
  have hdiag (i : ι) (hi : i ∈ I) : pairMoment σ i i = (Fintype.card Ω : ℝ) := by
    simp [pairMoment, ← pow_two, hsq i hi, nsmul_eq_mul]
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I,
        ((if i = j then (Fintype.card Ω : ℝ) else 0) +
         (if i = j then 0 else pairMoment σ i j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        simp [hdiag i hi]
      · simp [h]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      calc
        _ = ∑ _i ∈ I, (Fintype.card Ω : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [hi]
        _ = _ := by simp [nsmul_eq_mul]

/-- If every distinct pair has correlation strictly below t, the cardinality of the
subset satisfies the strict division-free bound. No sign of t is assumed. -/
theorem pair_threshold_card_mul_lt [DecidableEq ι]
    (I : Finset ι) (σ : ι → Ω → ℝ) {b t : ℝ} (hb : 0 ≤ b)
    (hmean : ∀ i ∈ I, b * (Fintype.card Ω : ℝ) ≤ ∑ x, σ i x)
    (hsq : ∀ i ∈ I, ∀ x, σ i x ^ 2 = 1)
    (hk : 1 < I.card)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      pairMoment σ i j < t * (Fintype.card Ω : ℝ)) :
    (I.card : ℝ) * (b ^ 2 - t) < 1 - t := by
  classical
  let N : ℝ := Fintype.card Ω
  have hN : 0 < N := by
    have hnat : 0 < Fintype.card Ω := Fintype.card_pos
    change 0 < (Fintype.card Ω : ℝ)
    exact_mod_cast hnat
  let A (i j : ι) : ℝ := if i = j then 0 else pairMoment σ i j
  let B (i j : ι) : ℝ := if i = j then 0 else t * N
  have hle (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) : A i j ≤ B i j := by
    by_cases h : i = j
    · simp [A, B, h]
    · simpa [A, B, h, N] using (hpair i hi j hj h).le
  obtain ⟨i₀, hi₀, j₀, hj₀, hne⟩ := Finset.one_lt_card.mp hk
  have hstrict : (∑ i ∈ I, ∑ j ∈ I, A i j) < ∑ i ∈ I, ∑ j ∈ I, B i j := by
    apply Finset.sum_lt_sum (fun i hi => Finset.sum_le_sum (hle i hi))
    refine ⟨i₀, hi₀, Finset.sum_lt_sum (hle i₀ hi₀) ?_⟩
    exact ⟨j₀, hj₀, by simpa [A, B, hne, N] using hpair i₀ hi₀ j₀ hj₀ hne⟩
  have hrow (i : ι) (hi : i ∈ I) :
      (∑ j ∈ I, B i j) = ((I.card : ℝ) - 1) * t * N := by
    calc
      _ = ∑ j ∈ I, (t * N - (if i = j then t * N else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i = j <;> simp [B, h]
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp [hi, nsmul_eq_mul] <;> ring
  have hB : (∑ i ∈ I, ∑ j ∈ I, B i j) = (I.card : ℝ) * ((I.card : ℝ) - 1) * t * N := by
    calc
      _ = ∑ _i ∈ I, ((I.card : ℝ) - 1) * t * N := Finset.sum_congr rfl hrow
      _ = _ := by simp [nsmul_eq_mul] <;> ring
  have hlow := sign_bias_sq_le_card_add_offDiagonal I σ hb hmean hsq
  change (b * I.card) ^ 2 * N ≤ (I.card : ℝ) * N + ∑ i ∈ I, ∑ j ∈ I, A i j at hlow
  rw [hB] at hstrict
  have hcard : 0 < (I.card : ℝ) := by exact_mod_cast (by omega : 0 < I.card)
  by_contra! h
  have hbad := mul_nonneg (mul_pos hcard hN).le (sub_nonneg.mpr h)
  nlinarith only [hlow, hstrict, hbad]

/-- Ratio form of the strict threshold when t is below the squared mean lower bound. -/
theorem pair_threshold_card_lt [DecidableEq ι]
    (I : Finset ι) (σ : ι → Ω → ℝ) {b t : ℝ} (hb : 0 ≤ b)
    (hmean : ∀ i ∈ I, b * (Fintype.card Ω : ℝ) ≤ ∑ x, σ i x)
    (hsq : ∀ i ∈ I, ∀ x, σ i x ^ 2 = 1)
    (hk : 1 < I.card) (ht : t < b ^ 2)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      pairMoment σ i j < t * (Fintype.card Ω : ℝ)) :
    (I.card : ℝ) < (1 - t) / (b ^ 2 - t) :=
  (lt_div_iff₀ (sub_pos.mpr ht)).2 (pair_threshold_card_mul_lt I σ hb hmean hsq hk hpair)

end MathFleet.W33.PositivePairCorrelation
#print "FLEET_AUDIT_520c5b4c90ce2c21a9c623723d8ae7fa"
#print axioms _root_.MathFleet.W33.PositivePairCorrelation.subset_mean_sq_le_gram
#print "FLEET_AUDIT_4df21ad9b79524ab0d635d873b872c0b"
#print axioms _root_.MathFleet.W33.PositivePairCorrelation.sign_bias_sq_le_card_add_offDiagonal
#print "FLEET_AUDIT_1a55c2703ec6605795ea35a8d56b27fa"
#print axioms _root_.MathFleet.W33.PositivePairCorrelation.pair_threshold_card_mul_lt
#print "FLEET_AUDIT_235df8e82894d073e50e96d760f7cf6c"
#print axioms _root_.MathFleet.W33.PositivePairCorrelation.pair_threshold_card_lt
