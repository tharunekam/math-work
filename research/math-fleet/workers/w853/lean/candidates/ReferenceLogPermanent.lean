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

private theorem derangement_sum (n : ℕ) (g : ℕ → ℕ) (g0 : g 0 = 0) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i),
      permutationWeight n g σ) = ((matrixPerm (toeplitzMatrix n g) : ℤ) : ℝ) := by
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), permutationWeight n g σ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro σ hσ missing
      have hn : ¬ ∀ i, σ i ≠ i := fun h => missing (Finset.mem_filter.mpr ⟨hσ,h⟩)
      push_neg at hn
      obtain ⟨i,hi⟩ := hn
      exact fixed_weight_zero g0 hi
    _ = _ := sum_terms n g

/-- A law from any positive reference band assignment supplies a logarithmic
supporting inequality for the permanent of every positive target assignment.
The matrix order one, whose permanent vanishes, is included. -/
theorem toeplitz_reference_log_support (n : ℕ) (base target : ℕ → ℕ)
    (hb0 : base 0 = 0) (ht0 : target 0 = 0)
    (hb : Set.MapsTo base (Set.Ico 1 n) (Set.Ico 1 n))
    (ht : Set.MapsTo target (Set.Ico 1 n) (Set.Ico 1 n)) :
    let w (g : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
      ∏ i : Fin n, ((toeplitzMatrix n g i (σ i) : ℤ) : ℝ)
    let B : ℝ := matrixPerm (toeplitzMatrix n base)
    let T : ℝ := matrixPerm (toeplitzMatrix n target)
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i),
      w base σ * Real.log (w target σ / w base σ)) ≤ B * Real.log (T / B) := by
  classical
  let der := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i)
  let b := permutationWeight n base
  let t := permutationWeight n target
  let B := ∑ σ ∈ der, b σ
  let T := ∑ σ ∈ der, t σ
  change (∑ σ ∈ der, b σ * Real.log (t σ / b σ)) ≤
    ((matrixPerm (toeplitzMatrix n base) : ℤ) : ℝ) *
      Real.log (((matrixPerm (toeplitzMatrix n target) : ℤ) : ℝ) /
        ((matrixPerm (toeplitzMatrix n base) : ℤ) : ℝ))
  rw [← derangement_sum n base hb0, ← derangement_sum n target ht0]
  change (∑ σ ∈ der, b σ * Real.log (t σ / b σ)) ≤ B * Real.log (T / B)
  by_cases he : der.Nonempty
  · have posB (σ) (hσ : σ ∈ der) : 0 < b σ :=
      weight_pos hb (Finset.mem_filter.mp hσ).2
    have posT (σ) (hσ : σ ∈ der) : 0 < t σ :=
      weight_pos ht (Finset.mem_filter.mp hσ).2
    have hB : 0 < B := Finset.sum_pos posB he
    have hT : 0 < T := Finset.sum_pos posT he
    have localBound (σ) (hσ : σ ∈ der) :
        b σ * (Real.log (t σ / b σ) - Real.log (T / B)) ≤ (B / T) * t σ - b σ := by
      have hbσ := posB σ hσ
      have htσ := posT σ hσ
      have hu := div_pos htσ hbσ
      have hv := div_pos hT hB
      calc
        _ = b σ * Real.log ((t σ / b σ) / (T / B)) := by
          rw [Real.log_div hu.ne' hv.ne']
        _ ≤ b σ * (((t σ / b σ) / (T / B)) - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hv)) hbσ.le
        _ = _ := by field_simp [hbσ.ne', hB.ne', hT.ne'] <;> ring
    have total := Finset.sum_le_sum localBound
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at total
    change (∑ σ ∈ der, b σ * Real.log (t σ / b σ)) - B * Real.log (T / B) ≤
      (B / T) * T - B at total
    have hnorm : (B / T) * T = B := by field_simp [hT.ne']
    linarith
  · have hempty : der = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simp [B, T, hempty]

end MathFleet.W853
