import OMAStatements.S_oeis_a263190

namespace A263190Fidelity

open Finset PowerSeries

/-- The geometric-sum coefficient argument from `proofs/oeis-a263190.lean`,
which credits `oeis-a113424.R1`, applied to two integer power series. -/
private theorem coeff_eq_of_equal_power (A B : PowerSeries ℤ) (n r : ℕ)
    (hr : 0 < r) (hA : constantCoeff A = 1) (hB : constantCoeff B = 1)
    (he : coeff n (A ^ r) = coeff n (B ^ r))
    (prev : ∀ i < n, coeff i A = coeff i B) : coeff n A = coeff n B := by
  let U : PowerSeries ℤ := ∑ i ∈ range r, A ^ i * B ^ (r - 1 - i)
  have hU : constantCoeff U = r := by simp [U, hA, hB]
  have identity : (A - B) * U = A ^ r - B ^ r := (Commute.all A B).mul_geom_sum₂ r
  have hz : coeff n ((A - B) * U) = 0 := by rw [identity, map_sub, he, sub_self]
  rw [coeff_mul, sum_eq_single_of_mem (n, 0) (by simp)] at hz
  · rw [map_sub, coeff_zero_eq_constantCoeff, hU] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hr.ne'))
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = n := by simpa using hij
    have hi : i < n := by
      by_contra! h
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp [prev i hi]

/-- The defining diagonal determines the entire integer generating function. -/
theorem unique {A B : PowerSeries ℤ} (hA : OMA.S_oeis_a263190.IsGF A)
    (hB : OMA.S_oeis_a263190.IsGF B) : A = B := by
  have hA0 : constantCoeff A = 1 := by
    simpa [coeff_zero_eq_constantCoeff] using hA 1 (by decide)
  have hB0 : constantCoeff B = 1 := by
    simpa [coeff_zero_eq_constantCoeff] using hB 1 (by decide)
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd : coeff n (A ^ ((n + 1) ^ 2)) = coeff n (B ^ ((n + 1) ^ 2)) := by
      simpa using (hA (n + 1) (by omega)).trans (hB (n + 1) (by omega)).symm
    exact coeff_eq_of_equal_power A B n ((n + 1) ^ 2) (by positivity) hA0 hB0 hd ih

end A263190Fidelity
