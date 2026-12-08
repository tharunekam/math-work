import Mathlib

namespace Erdos132.PrimeFieldTrace

theorem same_trace {K : Type*} [Field K] {x v : K} (hx : x ≠ 0) (hv : v ≠ 0)
    (h : v + v⁻¹ = x + x⁻¹) : v = x ∨ v = x⁻¹ := by
  have eq : (v - x) * (v - x⁻¹) = 0 := by
    calc
      (v - x) * (v - x⁻¹) = v * (v + v⁻¹ - (x + x⁻¹)) := by
        field_simp [hx, hv] <;> ring
      _ = 0 := by rw [h, sub_self, mul_zero]
  exact (mul_eq_zero.mp eq).imp sub_eq_zero.mp sub_eq_zero.mp

theorem frobenius_phase {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {x : K} (hx : x ≠ 0) (h : (x + x⁻¹) ^ p = x + x⁻¹) :
    x ^ p = x ∨ x ^ p = x⁻¹ := by
  apply same_trace hx (pow_ne_zero _ hx)
  rw [add_pow_char] at h
  simpa only [inv_pow] using h

theorem dyadic {K : Type*} [Field K] [CharP K 2] {x : K} (hx : x ≠ 0)
    (h : (x + x⁻¹) ^ 2 = x + x⁻¹) : x ^ 3 = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  rcases frobenius_phase 2 hx h with e | e
  · have f : x * (x - 1) = 0 := by linear_combination e
    have one := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left hx)
    rw [one, one_pow]
  · calc
      x ^ 3 = x ^ 2 * x := by ring
      _ = 1 := by rw [e, inv_mul_cancel₀ hx]

theorem ternary {K : Type*} [Field K] [CharP K 3] {x : K} (hx : x ≠ 0)
    (h : (x + x⁻¹) ^ 3 = x + x⁻¹) : x ^ 4 = 1 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases frobenius_phase 3 hx h with e | e
  · have f : x * (x ^ 2 - 1) = 0 := by linear_combination e
    have sq := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left hx)
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = 1 := by rw [sq, one_pow]
  · calc
      x ^ 4 = x ^ 3 * x := by ring
      _ = 1 := by rw [e, inv_mul_cancel₀ hx]

theorem eighth_order_trace {K : Type*} [Field K] {x : K} (hx : x ≠ 0)
    (h : x ^ 4 = -1) : (x + x⁻¹) ^ 2 = 2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hx)
  calc
    (x + x⁻¹) ^ 2 * x ^ 2 = (x ^ 2 + 1) ^ 2 := by field_simp [hx] <;> ring
    _ = 2 * x ^ 2 := by linear_combination h

#print axioms same_trace
#print axioms frobenius_phase
#print axioms dyadic
#print axioms ternary
#print axioms eighth_order_trace

end Erdos132.PrimeFieldTrace
