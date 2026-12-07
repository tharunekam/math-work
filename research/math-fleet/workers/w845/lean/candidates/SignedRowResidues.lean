import OMAStatements.S_mo_151173

namespace MathFleet.W845.ResidueRows

open PowerSeries OMA.S_mo_151173
open scoped BigOperators

private theorem coefficientProduct (m : ℕ) (A B : PowerSeries ℤ) :
    coeff m (A * B) =
      ∑ i ∈ Finset.range (m + 1), coeff i A * coeff (m - i) B := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_bij' (fun p _ => p.1) (fun i _ => (i, m - i))
  · rintro ⟨a, b⟩ hp
    have hab : a + b = m := Finset.mem_antidiagonal.mp hp
    apply Finset.mem_range.mpr
    dsimp
    omega
  · intro i hi
    have him := Finset.mem_range.mp hi
    apply Finset.mem_antidiagonal.mpr
    dsimp
    omega
  · rintro ⟨a, b⟩ hp
    have hab : a + b = m := Finset.mem_antidiagonal.mp hp
    apply Prod.ext
    · rfl
    · dsimp
      omega
  · intro i hi
    rfl
  · rintro ⟨a, b⟩ hp
    have hab : a + b = m := Finset.mem_antidiagonal.mp hp
    dsimp
    rw [show m - a = b by omega]

private theorem sparseRange (k n r : ℕ) (hk : 0 < k) (hr : r < k)
    (e v : ℕ → ℤ) :
    (∑ i ∈ Finset.range (k * n + r + 1),
      if k ∣ i then e (i / k) * v (k * n + r - i) else 0) =
      ∑ j ∈ Finset.range (n + 1), e j * v (k * (n - j) + r) := by
  classical
  have indices : (Finset.range (k * n + r + 1)).filter (fun i => k ∣ i) =
      (Finset.range (n + 1)).image (fun j => k * j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi, j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      by_contra! hj
      have hmul := Nat.mul_le_mul_left k hj
      rw [Nat.mul_succ] at hmul
      omega
    · rintro ⟨j, hj, rfl⟩
      have hmul := Nat.mul_le_mul_left k (show j ≤ n by omega)
      exact ⟨by omega, ⟨j, rfl⟩⟩
  calc
    _ = ∑ i ∈ (Finset.range (k * n + r + 1)).filter (fun i => k ∣ i),
          e (i / k) * v (k * n + r - i) := by rw [Finset.sum_filter]
    _ = ∑ j ∈ Finset.range (n + 1), e (k * j / k) * v (k * n + r - k * j) := by
      rw [indices, Finset.sum_image]
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hk hab
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := by
        have := Finset.mem_range.mp hj
        omega
      have split : k * (n - j) + k * j = k * n := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hjn]
      rw [Nat.mul_div_cancel_left j hk, show k * n + r - k * j = k * (n - j) + r by omega]

/-- Extracting one residue class of the actual sparse-factor product restores
its entire signed row as a factor of the extracted series. -/
theorem signed_row_divides_every_residue :
    ∀ (k r : ℕ), 0 < k → r < k →
      ∀ (e : ℕ → ℤ) (U : PowerSeries ℤ),
        (PowerSeries.mk fun n => coeff (k * n + r) (signedFactor k e * U)) =
        (PowerSeries.mk e) *
          (PowerSeries.mk fun n => coeff (k * n + r) U) := by
  intro k r hk hr e U
  ext n
  simp only [PowerSeries.coeff_mk]
  rw [coefficientProduct, coefficientProduct]
  simp only [signedFactor, PowerSeries.coeff_mk, ite_mul, zero_mul]
  exact sparseRange k n r hk hr e (fun i => coeff i U)

end MathFleet.W845.ResidueRows
