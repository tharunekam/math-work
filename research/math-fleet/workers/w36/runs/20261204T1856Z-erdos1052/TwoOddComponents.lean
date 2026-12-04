import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathFleet.W36.TwoOddComponents

/-- Two distinct odd components force the binary prime-power component to be at most four. -/
theorem binary_power_le_four {a x y : ℕ}
    (hxodd : Odd x) (hyodd : Odd y) (hx : 3 ≤ x) (hxy : x < y)
    (hbalance : (2 ^ a + 1) * (x + 1) * (y + 1) = 2 ^ (a + 1) * x * y) :
    2 ^ a ≤ 4 := by
  obtain ⟨k, hk⟩ := hxodd
  obtain ⟨l, hl⟩ := hyodd
  have hgap : x + 2 ≤ y := by omega
  have hy : 5 ≤ y := by omega
  have hxratio : 3 * (x + 1) ≤ 4 * x := by omega
  have hyratio : 5 * (y + 1) ≤ 6 * y := by omega
  have hratio : 5 * ((x + 1) * (y + 1)) ≤ 8 * (x * y) := by
    nlinarith [Nat.mul_le_mul hxratio hyratio]
  have hscaled := Nat.mul_le_mul_left (2 ^ a + 1) hratio
  rw [pow_succ] at hbalance
  have hmul : 2 ^ a * (x * y) ≤ 4 * (x * y) := by
    nlinarith [hscaled, hbalance]
  by_contra h
  have ht : 4 < 2 ^ a := by omega
  have hp : 0 < x * y := Nat.mul_pos (by omega) (by omega)
  have hstrict := Nat.mul_lt_mul_of_pos_right ht hp
  omega

/-- The exact arithmetic classification with two distinct odd components.
No primality assumptions on the components are used. -/
theorem classify {a x y : ℕ} (ha : 0 < a)
    (hxodd : Odd x) (hyodd : Odd y) (hx : 3 ≤ x) (hxy : x < y)
    (hbalance : (2 ^ a + 1) * (x + 1) * (y + 1) = 2 ^ (a + 1) * x * y) :
    (a = 1 ∧ x = 5 ∧ y = 9) ∨ (a = 2 ∧ x = 3 ∧ y = 5) := by
  have hpow := binary_power_le_four hxodd hyodd hx hxy hbalance
  have ha2 : a ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ a := by omega
    have h8 : 2 ^ 3 ≤ 2 ^ a := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) h3
    norm_num at h8
    omega
  obtain ⟨k, hk⟩ := hxodd
  obtain ⟨l, hl⟩ := hyodd
  have hgap : x + 2 ≤ y := by omega
  have ha_cases : a = 1 ∨ a = 2 := by omega
  rcases ha_cases with rfl | rfl
  · norm_num at hbalance
    have hx5 : x ≤ 5 := by
      by_contra h
      have hx6 : 6 ≤ x := by omega
      have hprod := Nat.mul_le_mul_right y hx6
      nlinarith [hbalance, hprod]
    have hx_cases : x = 3 ∨ x = 5 := by omega
    rcases hx_cases with rfl | rfl
    · nlinarith [hbalance]
    · left
      refine ⟨rfl, rfl, ?_⟩
      nlinarith [hbalance]
  · norm_num at hbalance
    have hx3 : x = 3 := by
      by_contra h
      have hx4 : 4 ≤ x := by omega
      have hprod := Nat.mul_le_mul_right y hx4
      nlinarith [hbalance, hprod]
    right
    refine ⟨rfl, hx3, ?_⟩
    rw [hx3] at hbalance
    nlinarith [hbalance]

/-- The represented natural number is sixty or ninety. -/
theorem product_eq_sixty_or_ninety {a x y : ℕ} (ha : 0 < a)
    (hxodd : Odd x) (hyodd : Odd y) (hx : 3 ≤ x) (hxy : x < y)
    (hbalance : (2 ^ a + 1) * (x + 1) * (y + 1) = 2 ^ (a + 1) * x * y) :
    2 ^ a * x * y = 60 ∨ 2 ^ a * x * y = 90 := by
  rcases classify ha hxodd hyodd hx hxy hbalance with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num

end MathFleet.W36.TwoOddComponents

#print axioms MathFleet.W36.TwoOddComponents.binary_power_le_four
#print axioms MathFleet.W36.TwoOddComponents.classify
#print axioms MathFleet.W36.TwoOddComponents.product_eq_sixty_or_ninety
