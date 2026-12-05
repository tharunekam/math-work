import Mathlib

namespace W68BinaryResidues

/-- The binary rectangle contains the entire band throughout an interval of
allowable offsets, not just at its endpoint. -/
theorem band_in_rectangle {k q s c n : ℕ} (hq : q = k + s)
    (slo : c + 3 ≤ s) (shi : s ≤ 2 * c + 2)
    (lo : (k + c + 1) ^ 2 ≤ n) (hi : n < (k + c + 3) ^ 2) :
    k * q ≤ n ∧ n ≤ q ^ 2 := by
  constructor
  · rw [hq]
    nlinarith [Nat.mul_le_mul_left k shi]
  · have le : k + c + 3 ≤ q := by omega
    exact (Nat.le_of_lt hi).trans (Nat.pow_le_pow_left le 2)

private theorem growth (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

/-- Every even residue class contains arbitrarily high completely covered
bands, assuming the explicit binary rectangle construction. -/
theorem covered_in_every_even_progression (realizable : ℕ → ℕ → Prop)
    (binary : ∀ m k n : ℕ, 2 ≤ k → k + 2 ≤ 2 ^ m → k % 2 = 0 →
      k * 2 ^ m ≤ n → n ≤ (2 ^ m) ^ 2 → realizable k n)
    (M a c K : ℕ) (hM : 0 < M) (hc : 2 * M ≤ c) :
    ∃ j : ℕ, K ≤ 2 * a + 2 * M * j ∧ ∀ n : ℕ,
      (2 * a + 2 * M * j + c + 1) ^ 2 ≤ n →
      n < (2 * a + 2 * M * j + c + 3) ^ 2 → realizable (2 * a + 2 * M * j) n := by
  let m := K + 2 * a + 2 * c + 2 * M + 6
  let q := 2 ^ m
  have hlarge : K + 2 * a + 2 * c + 2 * M + 7 ≤ q := by
    have h : m + 1 ≤ q := growth m
    dsimp [m] at h
    omega
  let t := q - (2 * a + c + 3)
  let j := t / (2 * M)
  let s := c + 3 + t % (2 * M)
  let k := 2 * a + 2 * M * j
  have split : t % (2 * M) + 2 * M * j = t := Nat.mod_add_div t (2 * M)
  have rest : t + (2 * a + c + 3) = q := by dsimp [t]; omega
  have rem : t % (2 * M) < 2 * M := Nat.mod_lt t (by omega)
  have eqn : q = k + s := by dsimp only [k, s]; omega
  have slo : c + 3 ≤ s := by dsimp only [s]; omega
  have shi : s ≤ 2 * c + 2 := by dsimp only [s]; omega
  have even : k % 2 = 0 := by dsimp only [k]; rw [Nat.mul_assoc]; omega
  have hk : K ≤ k := by omega
  refine ⟨j, hk, ?_⟩
  intro n lo hi
  obtain ⟨lower, upper⟩ := band_in_rectangle (k := k) eqn slo shi lo hi
  exact binary m k n (by omega) (show k + 2 ≤ q by omega) even lower upper

end W68BinaryResidues
