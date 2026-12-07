import Mathlib

namespace E1052FixedLayers

/-- Each subsequent value divides the preceding value plus one, with quotient at least two. -/
inductive ProperDivisorChain (q : ℤ) : ℤ → Prop where
  | start : ProperDivisorChain q q
  | extend {u v d : ℤ} (previous : ProperDivisorChain q u)
      (quotient : 2 ≤ d) (step : u + 1 = d * v) : ProperDivisorChain q v

theorem common_cofactor_state {N p q t : ℤ} (hp : 0 < p) (hN : N = p * q)
    (chain : ProperDivisorChain q t) :
    ∃ H K : ℤ, 0 ≤ K ∧ K < H ∧ N + K = H * t ∧ p ∣ H ∧ p ∣ K := by
  induction chain with
  | start =>
      exact ⟨p, 0, le_rfl, hp, by simpa using hN, dvd_rfl, dvd_zero p⟩
  | @extend u v d _ hd step ih =>
      obtain ⟨H, K, hK, hKH, hEq, hpH, hpK⟩ := ih
      have hH : 0 ≤ H := le_trans hK hKH.le
      have hDouble : H * 2 ≤ H * d := mul_le_mul_of_nonneg_left hd hH
      refine ⟨H * d, K + H, by omega, by omega, ?_,
        dvd_mul_of_dvd_left hpH d, dvd_add hpK hpH⟩
      calc
        N + (K + H) = H * (u + 1) := by linear_combination hEq
        _ = (H * d) * v := by rw [step]; ring

theorem common_cofactor_product_bound {N H K t M : ℤ}
    (hK : 0 ≤ K) (hKH : K < H) (hEq : N + K = H * t)
    (hM : 4 ≤ M) (ht : M - 1 ≤ t) :
    0 < H + K ∧ (H + K) * (M - 2) < 2 * N := by
  have hSum : 0 < H + K := by omega
  have hPos : 0 < (H - K) * (t + 1) := mul_pos (by omega) (by omega)
  have hIdentity : 2 * N - (H + K) * (t - 1) = (H - K) * (t + 1) := by
    linear_combination 2 * hEq
  have hMon : (H + K) * (M - 2) ≤ (H + K) * (t - 1) :=
    mul_le_mul_of_nonneg_left (by omega) hSum.le
  exact ⟨hSum, by omega⟩

theorem common_cofactor_divides_window_entry {N p H K t M e u D s : ℤ}
    (hM : M ≠ 0) (hEq : N + K = H * t) (hpH : p ∣ H)
    (ht : t + 1 = M * e) (hD : M * D = N + u)
    (hs : H + K = u + M * s) : p ∣ D + s := by
  have hZero : M * (D + s - H * e) = 0 := by
    calc
      M * (D + s - H * e) = M * D + M * s - H * (M * e) := by ring
      _ = 0 := by rw [hD, ← ht]; linear_combination hEq - hs
  have hFactor := (mul_eq_zero.mp hZero).resolve_left hM
  have hEntry : D + s = H * e := by omega
  rw [hEntry]
  exact dvd_mul_of_dvd_left hpH e

#print axioms common_cofactor_state
#print axioms common_cofactor_product_bound
#print axioms common_cofactor_divides_window_entry

end E1052FixedLayers
