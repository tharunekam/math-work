import Mathlib
namespace Fleet661

theorem common_gcd_reduced_norm_bound (t T g Q D C : ℕ)
    (ht : t = T * g) (hQ : Q = C * D) (hg : C ≤ g) :
    T * Q ≤ t * D := by
  rw [ht, hQ]
  calc
    T * (C * D) = (T * C) * D := by ring
    _ ≤ (T * g) * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left T hg)

theorem reduced_norm_cubed_collision (P Q U T t D : ℕ)
    (hU : U ≤ Q)
    (hP : P ≤ 2 * T ^ 3 * U) (hT : T * Q ≤ t * D) :
    P * Q ^ 2 ≤ 2 * t ^ 3 * D ^ 3 := by
  have hpow : (T * Q) ^ 3 ≤ (t * D) ^ 3 := by gcongr
  have h1 : P * Q ^ 2 ≤ (2 * T ^ 3 * U) * Q ^ 2 := Nat.mul_le_mul_right _ hP
  have h2 : (2 * T ^ 3 * U) * Q ^ 2 ≤ (2 * T ^ 3 * Q) * Q ^ 2 := by gcongr
  calc
    P * Q ^ 2 ≤ (2 * T ^ 3 * U) * Q ^ 2 := h1
    _ ≤ (2 * T ^ 3 * Q) * Q ^ 2 := h2
    _ = 2 * (T * Q) ^ 3 := by ring
    _ ≤ 2 * (t * D) ^ 3 := Nat.mul_le_mul_left 2 hpow
    _ = 2 * t ^ 3 * D ^ 3 := by ring

end Fleet661
