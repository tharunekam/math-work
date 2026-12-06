import Mathlib

namespace MathFleet.W28.PrimeRatios

private theorem determinant_step (M a b c d : ℕ)
    (hM : 0 < M) (ha : M ∣ a) (hc : M ∣ c) (h : a * d < c * b) :
    M + a * d ≤ c * b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hc
  rw [Nat.mul_assoc, Nat.mul_assoc] at h
  have hs : u * d < v * b := (Nat.mul_lt_mul_left hM).mp h
  calc
    M + M * u * d = M * (u * d + 1) := by ring
    _ ≤ M * (v * b) := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hs)
    _ = M * v * b := by ring

theorem scaled_fraction_packing :
    ∀ (M D N : ℕ) (a b : ℕ → ℕ), 0 < M →
    (∀ i ≤ N, 0 < b i ∧ b i ≤ D ∧ M ∣ a i) →
    (∀ i < N, a i * b (i + 1) < a (i + 1) * b i) →
    (N : ℝ) * M ≤ ((a N : ℝ) / b N - (a 0 : ℝ) / b 0) * (D : ℝ) ^ 2 := by
  intro M D N a b hM hbounds horder
  let x (i : ℕ) : ℝ := (a i : ℝ) / b i
  have step (i : ℕ) (hi : i < N) :
      (M : ℝ) ≤ (x (i+1) - x i) * (D : ℝ) ^ 2 := by
    obtain ⟨bi, ui, ai⟩ := hbounds i (Nat.le_of_lt hi)
    obtain ⟨bj, uj, aj⟩ := hbounds (i+1) (by omega)
    have br : (0 : ℝ) < b i := by exact_mod_cast bi
    have bs : (0 : ℝ) < b (i+1) := by exact_mod_cast bj
    have det := determinant_step M (a i) (b i) (a (i+1)) (b (i+1))
      hM ai aj (horder i hi)
    have detR : (M : ℝ) + (a i : ℝ) * b (i+1) ≤ (a (i+1) : ℝ) * b i := by
      exact_mod_cast det
    have cross : (x (i+1) - x i) * ((b i : ℝ) * b (i+1)) =
        (a (i+1) : ℝ) * b i - (a i : ℝ) * b (i+1) := by
      dsimp [x]
      field_simp [ne_of_gt br, ne_of_gt bs] <;> ring
    have raw : (M : ℝ) ≤ (x (i+1) - x i) * ((b i : ℝ) * b (i+1)) := by
      rw [cross]
      linarith
    have movement : 0 ≤ x (i+1) - x i := by
      by_contra! hneg
      have hn := mul_neg_of_neg_of_pos hneg (mul_pos br bs)
      have hpos : (0 : ℝ) < M := by exact_mod_cast hM
      linarith
    have ub : (b i : ℝ) * b (i+1) ≤ (D : ℝ) ^ 2 := by
      have hn := Nat.mul_le_mul ui uj
      rw [pow_two]
      exact_mod_cast hn
    exact raw.trans (mul_le_mul_of_nonneg_left ub movement)
  have total (k : ℕ) (hk : k ≤ N) :
      (k : ℝ) * M ≤ (x k - x 0) * (D : ℝ) ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ih' := ih (by omega)
      have h := step k (by omega)
      push_cast
      nlinarith only [ih', h]
  exact total N le_rfl

end MathFleet.W28.PrimeRatios
