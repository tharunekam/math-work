import OMAStatements.S_oeis_a085807
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
open OMA.S_oeis_a085807

namespace MathFleet.W853

private noncomputable def permutationWeight (n : ℕ) (g : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i : Fin n, ((toeplitzMatrix n g i (σ i) : ℤ) : ℝ)

private theorem weight_nonneg (n : ℕ) (g : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) :
    0 ≤ permutationWeight n g σ := by
  unfold permutationWeight
  apply Finset.prod_nonneg
  intro i _
  change 0 ≤ (((g _ : ℕ) : ℤ) : ℝ)
  positivity

private theorem distance_mem {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ∈ Set.Ico 1 n := by
  have hv : i.val ≠ j.val := fun eq => hne (Fin.ext eq)
  have hi := i.isLt
  have hj := j.isLt
  rcases Int.natAbs_eq ((i.val : ℤ) - (j.val : ℤ)) with h | h <;>
    constructor <;> omega

private theorem weight_pos {n : ℕ} {g : ℕ → ℕ}
    (maps : Set.MapsTo g (Set.Ico 1 n) (Set.Ico 1 n))
    {σ : Equiv.Perm (Fin n)} (deranges : ∀ i, σ i ≠ i) : 0 < permutationWeight n g σ := by
  unfold permutationWeight
  apply Finset.prod_pos
  intro i _
  have hd := distance_mem (Ne.symm (deranges i))
  have hg : 0 < g (Int.natAbs ((i.val : ℤ) - ((σ i).val : ℤ))) := (maps hd).1
  change 0 < (((g _ : ℕ) : ℤ) : ℝ)
  exact_mod_cast hg

private theorem fixed_weight_zero {n : ℕ} {g : ℕ → ℕ} (g0 : g 0 = 0)
    {σ : Equiv.Perm (Fin n)} {i : Fin n} (hi : σ i = i) : permutationWeight n g σ = 0 := by
  unfold permutationWeight
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [toeplitzMatrix, hi, g0]

private theorem sum_terms (n : ℕ) (g : ℕ → ℕ) :
    (∑ σ : Equiv.Perm (Fin n), permutationWeight n g σ) =
      ((matrixPerm (toeplitzMatrix n g) : ℤ) : ℝ) := by
  let φ : ℤ →+* ℝ := Int.castRingHom ℝ
  change (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, φ (toeplitzMatrix n g i (σ i))) =
    φ (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, toeplitzMatrix n g i (σ i))
  simp only [map_sum, map_prod]

/-- Jensen's comparison for the registered Toeplitz permanent. The premise is
the mean log weight ratio under the natural derangement weights, normalized
by the registered value `a n`. At a zero natural permanent the conclusion
follows directly from nonnegativity. -/
theorem toeplitz_of_expected_log_nonneg (n : ℕ) (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
    (hmean :
      let w (g : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
        ∏ i : Fin n, ((toeplitzMatrix n g i (σ i) : ℤ) : ℝ)
      0 ≤ ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i)),
        (w id σ / (a n : ℝ)) * Real.log (w f σ / w id σ)) :
    a n ≤ matrixPerm (toeplitzMatrix n f) := by
  classical
  let der : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ => ∀ i, σ i ≠ i)
  change 0 ≤ ∑ σ ∈ der,
    (permutationWeight n id σ / (a n : ℝ)) * Real.log (permutationWeight n f σ / permutationWeight n id σ) at hmean
  have sum_der (g : ℕ → ℕ) (g0 : g 0 = 0) :
      (∑ σ ∈ der, permutationWeight n g σ) = ((matrixPerm (toeplitzMatrix n g) : ℤ) : ℝ) := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin n), permutationWeight n g σ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro σ hσ missing
        have hn : ¬ ∀ i, σ i ≠ i := fun h =>
          missing (Finset.mem_filter.mpr ⟨hσ, h⟩)
        push_neg at hn
        obtain ⟨i, hi⟩ := hn
        exact fixed_weight_zero g0 hi
      _ = _ := sum_terms n g
  have natural : (∑ σ ∈ der, permutationWeight n id σ) = (a n : ℝ) := sum_der id rfl
  have changed := sum_der f hf0
  have hn : 0 ≤ (a n : ℝ) := by
    rw [← natural]
    exact Finset.sum_nonneg (fun σ _ => weight_nonneg n id σ)
  have hc : 0 ≤ ((matrixPerm (toeplitzMatrix n f) : ℤ) : ℝ) := by
    rw [← changed]
    exact Finset.sum_nonneg (fun σ _ => weight_nonneg n f σ)
  by_cases hzero : (a n : ℝ) = 0
  · have answer : (a n : ℝ) ≤ ((matrixPerm (toeplitzMatrix n f) : ℤ) : ℝ) := by
      simpa only [hzero] using hc
    exact_mod_cast answer
  have bound :
      (∑ σ ∈ der, (permutationWeight n id σ / (a n : ℝ)) * Real.log (permutationWeight n f σ / permutationWeight n id σ)) *
        (a n : ℝ) ≤ ∑ σ ∈ der, (permutationWeight n f σ - permutationWeight n id σ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro σ hσ
    have hder : ∀ i, σ i ≠ i := (Finset.mem_filter.mp hσ).2
    have hD : 0 < permutationWeight n id σ := weight_pos (g := id) (by intro i hi; exact hi) hder
    have hF : 0 < permutationWeight n f σ := weight_pos hf.1 hder
    have hlog := Real.log_le_sub_one_of_pos (div_pos hF hD)
    calc
      _ = permutationWeight n id σ * Real.log (permutationWeight n f σ / permutationWeight n id σ) := by
        field_simp [hzero] <;> ring
      _ ≤ permutationWeight n id σ * (permutationWeight n f σ / permutationWeight n id σ - 1) :=
        mul_le_mul_of_nonneg_left hlog hD.le
      _ = permutationWeight n f σ - permutationWeight n id σ := by field_simp [hD.ne'] <;> ring
  rw [Finset.sum_sub_distrib, changed, natural] at bound
  have answer : (a n : ℝ) ≤ ((matrixPerm (toeplitzMatrix n f) : ℤ) : ℝ) :=
    sub_nonneg.mp ((mul_nonneg hmean hn).trans bound)
  exact_mod_cast answer

end MathFleet.W853
