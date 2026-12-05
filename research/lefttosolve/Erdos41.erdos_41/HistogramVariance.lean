module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

/-!
# Noncyclic histogram autocorrelations for Erdős 41

For two equally large lists of distinct histogram bins, the omitted bins control
the error in the linear terms. Their quadratic cross term has lower bound equal
to minus the total centered energy. These estimates apply without cyclic
wrapping, including when the two lists overlap.
-/

open Finset
namespace Erdos41.Histogram

private theorem square_subsum {α : Type*} [Fintype α] (u : α → ℝ) (s : Finset α) :
    ∑ i ∈ s, (u i)^2 ≤ ∑ i, (u i)^2 := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ => sq_nonneg _)

/-- A centered histogram restricted to selected bins can lose at most the
Cauchy--Schwarz mass of the omitted bins. -/
theorem centered_subsum_lower {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → ℝ) (hu : ∑ i, u i = 0) (s : Finset α) :
    - (Real.sqrt (((sᶜ).card : ℕ) : ℝ) * Real.sqrt (∑ i, (u i)^2)) ≤ ∑ i ∈ s, u i := by
  have hsum : (∑ i ∈ s, u i) + (∑ i ∈ sᶜ, u i) = 0 := by
    rw [Finset.sum_add_sum_compl, hu]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt sᶜ (fun _ => (1 : ℝ)) u
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  have h := hc.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (square_subsum u sᶜ)) (Real.sqrt_nonneg _))
  linarith

/-- Let the two embeddings enumerate the left and right endpoints of any partial
matching of bins. With centered occupancies `u` and mean `a`, this is precisely
the unnormalized finite histogram bound. -/
theorem noncyclic_histogram_lower {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (l r : β ↪ α) (u : α → ℝ) (a : ℝ) (ha : 0 ≤ a) (hu : ∑ i, u i = 0) :
    (Fintype.card β : ℝ) * a^2 -
      2 * a * (Real.sqrt ((Fintype.card α - Fintype.card β : ℕ) : ℝ) *
        Real.sqrt (∑ i, (u i)^2)) - (∑ i, (u i)^2)
      ≤ ∑ j, (a + u (l j)) * (a + u (r j)) := by
  classical
  let A := ∑ i, (u i)^2
  let B := Real.sqrt ((Fintype.card α - Fintype.card β : ℕ) : ℝ) * Real.sqrt A
  have hs (e : β ↪ α) : -B ≤ ∑ j, u (e j) := by
    simpa [B, A, Finset.card_compl] using centered_subsum_lower u hu (Finset.univ.map e)
  have he (e : β ↪ α) : (∑ j, (u (e j))^2) ≤ A := by
    simpa [A] using square_subsum u (Finset.univ.map e)
  have hcross : -A ≤ ∑ j, u (l j) * u (r j) := by
    have h : 0 ≤ ∑ j, (u (l j) + u (r j))^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hx (j : β) : (u (l j) + u (r j))^2 =
        (u (l j))^2 + (u (r j))^2 + 2 * (u (l j) * u (r j)) := by ring
    simp_rw [hx] at h
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    linarith [he l, he r]
  have hx (j : β) : (a + u (l j)) * (a + u (r j)) =
      a^2 + a * (u (l j) + u (r j)) + u (l j) * u (r j) := by ring
  simp_rw [hx]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card β : ℝ) * a^2 - 2 * a * B - A ≤ _
  have hlinear := mul_le_mul_of_nonneg_left (add_le_add (hs l) (hs r)) ha
  linarith

/-- The injection enumerating `k` consecutive bins starting at `offset`. -/
def offsetBins (k J offset : ℕ) (h : k + offset ≤ J) : Fin k ↪ Fin J where
  toFun i := ⟨i.val + offset, by have := i.isLt; omega⟩
  inj' := by
    intro i j hij
    apply Fin.ext
    have hx := congrArg Fin.val hij
    change i.val + offset = j.val + offset at hx
    omega

/-- For a histogram with `J = k + 2m + 1` bins, pair bins `m+1+i` with
`2m+1+i` for `0≤i<k`. This is the noncyclic centered-variance estimate in the
mesoscopic bin argument, with exactly `2m+1` omitted bins on either side. -/
theorem shifted_bins_lower (k m : ℕ) (n : Fin (k+2*m+1) → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hmean : ∑ i, n i = ((k+2*m+1 : ℕ) : ℝ) * a) :
    (k : ℝ) * a^2 - 2 * a * (Real.sqrt ((2*m+1 : ℕ) : ℝ) *
      Real.sqrt (∑ i, (n i-a)^2)) - (∑ i, (n i-a)^2) ≤
      ∑ i, n (offsetBins k (k+2*m+1) (m+1) (by omega) i) *
        n (offsetBins k (k+2*m+1) (2*m+1) (by omega) i) := by
  let l := offsetBins k (k+2*m+1) (m+1) (by omega)
  let r := offsetBins k (k+2*m+1) (2*m+1) (by omega)
  have hcenter : (∑ i, (n i-a)) = 0 := by
    rw [Finset.sum_sub_distrib, hmean]
    simp [nsmul_eq_mul]
  have h := noncyclic_histogram_lower l r (fun i => n i-a) a ha hcenter
  have hj : k+2*m+1-k = 2*m+1 := by omega
  have hx (x : ℝ) : a+(x-a) = x := by ring
  simpa only [Fintype.card_fin, hj, hx] using h

end Erdos41.Histogram
#print axioms Erdos41.Histogram.noncyclic_histogram_lower
#print axioms Erdos41.Histogram.shifted_bins_lower
