import Mathlib

/-!
# Finite covariance obstruction for signed packings

This module proves the quadratic-form and covariance part of the written packing
argument. Incidence identities, pruning bounds, and a positive centered test vector
are explicit hypotheses of the final theorem; no combinatorial assembly is asserted.
-/

open scoped BigOperators

namespace W34Covariance

/-- A symmetric matrix with bounded absolute row sums has a bounded quadratic form. -/
theorem abs_row_quadratic_bound
    {ι : Type*} (s : Finset ι) (E : ι → ι → ℝ) (x : ι → ℝ) (e : ℝ)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, E i j = E j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, |E i j| ≤ e) :
    |∑ i ∈ s, ∑ j ∈ s, E i j * x i * x j| ≤
      e * ∑ i ∈ s, (x i) ^ 2 := by
  have hpoint (i j : ι) :
      2 * |E i j * x i * x j| ≤ |E i j| * ((x i) ^ 2 + (x j) ^ 2) := by
    have hxy : 2 * |x i| * |x j| ≤ (x i) ^ 2 + (x j) ^ 2 := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    rw [abs_mul, abs_mul]
    calc
      _ = |E i j| * (2 * |x i| * |x j|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
  have hRows :
      (∑ i ∈ s, ∑ j ∈ s, |E i j| * (x i) ^ 2) =
        ∑ i ∈ s, (∑ j ∈ s, |E i j|) * (x i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
  have hColumns :
      (∑ i ∈ s, ∑ j ∈ s, |E i j| * (x j) ^ 2) =
        ∑ i ∈ s, (∑ j ∈ s, |E i j|) * (x i) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j hj i hi]
  have hTotal :
      (∑ i ∈ s, ∑ j ∈ s, |E i j| * ((x i) ^ 2 + (x j) ^ 2)) ≤
        2 * e * ∑ i ∈ s, (x i) ^ 2 := by
    calc
      _ = 2 * (∑ i ∈ s, (∑ j ∈ s, |E i j|) * (x i) ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hRows, hColumns]
        ring
      _ ≤ 2 * (∑ i ∈ s, e * (x i) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hTwice :
      2 * (∑ i ∈ s, ∑ j ∈ s, |E i j * x i * x j|) ≤
        ∑ i ∈ s, ∑ j ∈ s, |E i j| * ((x i) ^ 2 + (x j) ^ 2) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpoint i j))
  have hAbs :
      |∑ i ∈ s, ∑ j ∈ s, E i j * x i * x j| ≤
        ∑ i ∈ s, ∑ j ∈ s, |E i j * x i * x j| := by
    calc
      _ ≤ ∑ i ∈ s, |∑ j ∈ s, E i j * x i * x j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
  nlinarith

/-- Cauchy-Schwarz controls the rank-one mean correction in a covariance form. -/
theorem covariance_lower_bound
    {ι : Type*} (s : Finset ι) (C : ι → ι → ℝ) (w x : ι → ℝ)
    (f a b : ℝ) (hf : 0 < f)
    (hquad : a * (∑ i ∈ s, (x i) ^ 2) ≤
      ∑ i ∈ s, ∑ j ∈ s, C i j * x i * x j)
    (hmean : (∑ i ∈ s, (w i) ^ 2) ≤ b * f) :
    (a - b) * (∑ i ∈ s, (x i) ^ 2) ≤
      (∑ i ∈ s, ∑ j ∈ s, C i j * x i * x j) -
        (∑ i ∈ s, w i * x i) ^ 2 / f := by
  have hK : 0 ≤ ∑ i ∈ s, (x i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s w x
  have hBound := mul_le_mul_of_nonneg_right hmean hK
  have hDiv :
      (∑ i ∈ s, w i * x i) ^ 2 / f ≤ b * (∑ i ∈ s, (x i) ^ 2) := by
    apply (div_le_iff₀ hf).mpr
    nlinarith
  nlinarith

/-- The centered constant-off-diagonal kernel acts by its nonconstant eigenvalue. -/
theorem centered_kernel_quadratic
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (c n : ℝ)
    (hzero : ∑ i ∈ s, x i = 0) :
    (∑ i ∈ s, ∑ j ∈ s,
      c * ((if i = j then n else 0) - 1) * x i * x j) =
        c * n * ∑ i ∈ s, (x i) ^ 2 := by
  have hInner (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, c * ((if i = j then n else 0) - 1) * x i * x j) =
        c * n * (x i) ^ 2 - c * x i * (∑ j ∈ s, x j) := by
    calc
      _ = ∑ j ∈ s,
          ((if i = j then c * n * (x i) ^ 2 else 0) - c * x i * x j) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hij : i = j
        · subst j
          simp only [ite_true]
          ring
        · simp only [hij, ite_false]
          ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [hi]
  calc
    _ = ∑ i ∈ s, c * n * (x i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hInner i hi, hzero]
      ring
    _ = _ := by rw [Finset.mul_sum]

/-- The numerical covariance estimate after all-good-block pruning. -/
theorem packing_covariance_lower_bound
    {ι : Type*} (s : Finset ι) (C E : ι → ι → ℝ) (w x : ι → ℝ) (f : ℝ)
    (hsize : 6 ≤ s.card)
    (hcount : (s.card : ℝ) ^ 3 / 36 ≤ f)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, E i j = E j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, |E i j| ≤ 7 * (s.card : ℝ) ^ 2 / 54)
    (hmean : ∀ i ∈ s, |w i| ≤ (s.card : ℝ) ^ 2 / 54)
    (hdecomp :
      (∑ i ∈ s, ∑ j ∈ s, C i j * x i * x j) =
        (s.card : ℝ) * ((s.card : ℝ) - 2) / 3 * (∑ i ∈ s, (x i) ^ 2) +
          ∑ i ∈ s, ∑ j ∈ s, E i j * x i * x j) :
    (13 / 162 : ℝ) * (s.card : ℝ) ^ 2 * (∑ i ∈ s, (x i) ^ 2) ≤
      (∑ i ∈ s, ∑ j ∈ s, C i j * x i * x j) -
        (∑ i ∈ s, w i * x i) ^ 2 / f := by
  have hn : (6 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hsize
  have hn0 : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have hnpos : 0 < (s.card : ℝ) := by linarith
  have hf : 0 < f := lt_of_lt_of_le (by positivity) hcount
  have hK : 0 ≤ ∑ i ∈ s, (x i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hW :
      (∑ i ∈ s, (w i) ^ 2) ≤ ((s.card : ℝ) ^ 2 / 81) * f := by
    calc
      _ ≤ ∑ _i ∈ s, ((s.card : ℝ) ^ 2 / 54) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hBounds := abs_le.mp (hmean i hi)
        have hProduct := mul_nonneg
          (sub_nonneg.mpr hBounds.2)
          (show 0 ≤ (s.card : ℝ) ^ 2 / 54 + w i by linarith)
        nlinarith
      _ = (s.card : ℝ) * ((s.card : ℝ) ^ 2 / 54) ^ 2 := by simp
      _ = ((s.card : ℝ) ^ 2 / 81) * ((s.card : ℝ) ^ 3 / 36) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by positivity)
  have hError := abs_row_quadratic_bound s E x
    (7 * (s.card : ℝ) ^ 2 / 54) hsym hrow
  have hErrorLower := (abs_le.mp hError).1
  have hBase :
      2 * (s.card : ℝ) ^ 2 / 9 ≤ (s.card : ℝ) * ((s.card : ℝ) - 2) / 3 := by
    have h := mul_nonneg hn0 (sub_nonneg.mpr hn)
    nlinarith
  have hQ :
      (2 * (s.card : ℝ) ^ 2 / 9 - 7 * (s.card : ℝ) ^ 2 / 54) *
        (∑ i ∈ s, (x i) ^ 2) ≤
          ∑ i ∈ s, ∑ j ∈ s, C i j * x i * x j := by
    have h := mul_le_mul_of_nonneg_right hBase hK
    nlinarith [hdecomp]
  have hCov := covariance_lower_bound s C w x f
    (2 * (s.card : ℝ) ^ 2 / 9 - 7 * (s.card : ℝ) ^ 2 / 54)
    ((s.card : ℝ) ^ 2 / 81) hf hQ hW
  calc
    _ = ((2 * (s.card : ℝ) ^ 2 / 9 - 7 * (s.card : ℝ) ^ 2 / 54) -
        (s.card : ℝ) ^ 2 / 81) * (∑ i ∈ s, (x i) ^ 2) := by ring
    _ ≤ _ := hCov

/-- A finite Gram quadratic form is the sum of squared block dot products. -/
theorem gram_quadratic_eq_sum_sq
    {ι κ : Type*} (s : Finset ι) (T : Finset κ) (v : κ → ι → ℝ) (x : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (∑ e ∈ T, v e i * v e j) * x i * x j) =
      ∑ e ∈ T, (∑ i ∈ s, v e i * x i) ^ 2 := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ e ∈ T, (v e i * x i) * (v e j * x j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      ring
    _ = ∑ i ∈ s, ∑ e ∈ T, ∑ j ∈ s, (v e i * x i) * (v e j * x j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ e ∈ T, ∑ i ∈ s, ∑ j ∈ s, (v e i * x i) * (v e j * x j) := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

/-- The dot product of the block sum is the sum of the block dot products. -/
theorem mean_dot_eq_sum
    {ι κ : Type*} (s : Finset ι) (T : Finset κ) (v : κ → ι → ℝ) (x : ι → ℝ) :
    (∑ i ∈ s, (∑ e ∈ T, v e i) * x i) =
      ∑ e ∈ T, ∑ i ∈ s, v e i * x i := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- A family with constant dot product has zero variance in that direction. -/
theorem constant_dot_covariance_zero
    {ι κ : Type*} (s : Finset ι) (T : Finset κ) (v : κ → ι → ℝ)
    (x : ι → ℝ) (t : ℝ) (hT : 0 < (T.card : ℝ))
    (hdot : ∀ e ∈ T, ∑ i ∈ s, v e i * x i = t) :
    (∑ i ∈ s, ∑ j ∈ s, (∑ e ∈ T, v e i * v e j) * x i * x j) -
      (∑ i ∈ s, (∑ e ∈ T, v e i) * x i) ^ 2 / (T.card : ℝ) = 0 := by
  rw [gram_quadratic_eq_sum_sq, mean_dot_eq_sum]
  have hQ : (∑ e ∈ T, (∑ i ∈ s, v e i * x i) ^ 2) = (T.card : ℝ) * t ^ 2 := by
    calc
      _ = ∑ _e ∈ T, t ^ 2 := Finset.sum_congr rfl (fun e he => by rw [hdot e he])
      _ = _ := by simp
  have hD : (∑ e ∈ T, ∑ i ∈ s, v e i * x i) = (T.card : ℝ) * t := by
    calc
      _ = ∑ _e ∈ T, t := Finset.sum_congr rfl hdot
      _ = _ := by simp
  rw [hQ, hD]
  have hDiv : ((T.card : ℝ) * t) ^ 2 / (T.card : ℝ) = (T.card : ℝ) * t ^ 2 := by
    apply (div_eq_iff (ne_of_gt hT)).mpr
    ring
  rw [hDiv, sub_self]

/-- Incidence identities with the pruned bounds contradict a nonzero constant-dot direction. -/
theorem packing_covariance_contradiction
    {ι κ : Type*} [DecidableEq ι]
    (s : Finset ι) (T : Finset κ) (v : κ → ι → ℝ)
    (E : ι → ι → ℝ) (x : ι → ℝ) (t : ℝ)
    (hsize : 6 ≤ s.card)
    (hcount : (s.card : ℝ) ^ 3 / 36 ≤ (T.card : ℝ))
    (hzero : ∑ i ∈ s, x i = 0)
    (hpositive : 0 < ∑ i ∈ s, (x i) ^ 2)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, E i j = E j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, |E i j| ≤ 7 * (s.card : ℝ) ^ 2 / 54)
    (hmean : ∀ i ∈ s, |∑ e ∈ T, v e i| ≤ (s.card : ℝ) ^ 2 / 54)
    (hentries : ∀ i ∈ s, ∀ j ∈ s,
      (∑ e ∈ T, v e i * v e j) =
        ((s.card : ℝ) - 2) / 3 *
          ((if i = j then (s.card : ℝ) else 0) - 1) + E i j)
    (hdot : ∀ e ∈ T, ∑ i ∈ s, v e i * x i = t) :
    False := by
  have hn : (6 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hsize
  have hnpos : 0 < (s.card : ℝ) := by linarith
  have hT : 0 < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hcount
  have hdecomp :
      (∑ i ∈ s, ∑ j ∈ s, (∑ e ∈ T, v e i * v e j) * x i * x j) =
        (s.card : ℝ) * ((s.card : ℝ) - 2) / 3 * (∑ i ∈ s, (x i) ^ 2) +
          ∑ i ∈ s, ∑ j ∈ s, E i j * x i * x j := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s,
          (((s.card : ℝ) - 2) / 3 *
            ((if i = j then (s.card : ℝ) else 0) - 1) + E i j) * x i * x j := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [hentries i hi j hj]
      _ = (∑ i ∈ s, ∑ j ∈ s,
          ((s.card : ℝ) - 2) / 3 *
            ((if i = j then (s.card : ℝ) else 0) - 1) * x i * x j) +
            ∑ i ∈ s, ∑ j ∈ s, E i j * x i * x j := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      _ = _ := by
        rw [centered_kernel_quadratic s x (((s.card : ℝ) - 2) / 3) (s.card : ℝ) hzero]
        ring
  have hLower := packing_covariance_lower_bound s
    (fun i j => ∑ e ∈ T, v e i * v e j) E
    (fun i => ∑ e ∈ T, v e i) x (T.card : ℝ)
    hsize hcount hsym hrow hmean hdecomp
  have hZero := constant_dot_covariance_zero s T v x t hT hdot
  rw [hZero] at hLower
  have hStrict : 0 < (13 / 162 : ℝ) * (s.card : ℝ) ^ 2 *
      (∑ i ∈ s, (x i) ^ 2) := by positivity
  linarith

end W34Covariance
