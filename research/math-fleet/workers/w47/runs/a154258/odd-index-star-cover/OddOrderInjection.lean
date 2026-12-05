import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/- Supporting candidate, not a proof of A154258. -/
namespace W47OddOrderInjection

theorem sub_inv_injective {K : Type*} [Field K] {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x*y ≠ -1)
    (h : x - x⁻¹ = y - y⁻¹) : x = y := by
  have hz : (x-y)*(x*y+1) = 0 := by
    calc
      (x-y)*(x*y+1) = (x - x⁻¹ - (y - y⁻¹))*(x*y) := by
        field_simp [hx, hy] <;> ring
      _ = 0 := by rw [h]; ring
  rcases mul_eq_zero.mp hz with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    apply hxy
    linear_combination h2

theorem odd_root_sub_inv_injective {K : Type*} [Field K] {x y : K}
    (k : ℕ) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hchar : (-1 : K) ≠ 1)
    (hx : x^(2*k+1) = 1) (hy : y^(2*k+1) = 1)
    (h : x - x⁻¹ = y - y⁻¹) : x = y := by
  apply sub_inv_injective hx0 hy0 _ h
  intro hh
  have hp : (x*y)^(2*k+1) = 1 := by rw [mul_pow, hx, hy, mul_one]
  have hn : (-1 : K)^(2*k+1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hh, hn] at hp
  exact hchar hp

#print axioms W47OddOrderInjection.odd_root_sub_inv_injective
end W47OddOrderInjection
