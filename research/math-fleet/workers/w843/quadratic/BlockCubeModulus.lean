import BlockShiftedRanks
import BlockNineteen

/-! Cubed divisor-modulus bounds after separating the exceptional prime. -/

namespace Fleet687.Bonferroni

open Finset Nat

theorem shifted_cubed_modulus (x m : ℕ) (hm : 2 ≤ m) (cap : ℕ → ℕ)
    (below_x : ∀ j < m, cap j ≤ x)
    (scale : ∀ j < m, cap j ≤ 2^(2^(m-j)))
    (last : blockScale m ≤ (2*x)^2) :
    (2*x*(∏ j ∈ range m, (cap j)^(2*shiftedOrder j)))^3 ≤ 2^19*x^43 := by
  let E := ((range m).erase 0).erase 1
  let A := ∑ j ∈ E, (2*shiftedOrder j)*2^(m-j)
  let tail := ∏ j ∈ E, (cap j)^(2*shiftedOrder j)
  have zero : 0 ∈ range m := mem_range.mpr (by omega)
  have one : 1 ∈ (range m).erase 0 :=
    mem_erase.mpr ⟨by decide, mem_range.mpr (by omega)⟩
  have linear_tail : tail ≤ 2^A := by
    calc
      _ ≤ ∏ j ∈ E, (2 : ℕ)^((2*shiftedOrder j)*2^(m-j)) := by
        apply prod_le_prod'
        intro j member
        have within := mem_range.mp (mem_erase.mp (mem_erase.mp member).2).2
        calc
          _ ≤ (2^(2^(m-j)))^(2*shiftedOrder j) :=
            Nat.pow_le_pow_left (scale j within) _
          _ = _ := by rw [← pow_mul, Nat.mul_comm (2^(m-j))]
      _ = _ := prod_pow_eq_pow_sum ..
  have cubed_tail : tail^3 ≤ (blockScale m)^8 := by
    calc
      _ ≤ (2^A)^3 := Nat.pow_le_pow_left linear_tail 3
      _ = 2^(3*A) := by rw [← pow_mul, Nat.mul_comm A]
      _ ≤ 2^(8*2^m) := Nat.pow_le_pow_right (by decide) (shifted_tail_exponents m hm)
      _ = (blockScale m)^8 := by unfold blockScale; rw [← pow_mul, Nat.mul_comm]
  have product_eq : (∏ j ∈ range m, (cap j)^(2*shiftedOrder j)) =
      (cap 0)^4*(cap 1)^4*tail := by
    rw [← prod_erase_mul (range m) (fun j => (cap j)^(2*shiftedOrder j)) zero,
      ← prod_erase_mul ((range m).erase 0) (fun j => (cap j)^(2*shiftedOrder j)) one]
    change (tail*(cap 1)^4)*(cap 0)^4 = (cap 0)^4*(cap 1)^4*tail
    ring
  have first : (cap 0)^4*(cap 1)^4 ≤ x^8 := by
    calc
      _ ≤ x^4*x^4 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (below_x 0 (by omega)) 4)
        (Nat.pow_le_pow_left (below_x 1 (by omega)) 4)
      _ = _ := by ring
  rw [product_eq]
  calc
    _ ≤ (2*x*(x^8*tail))^3 := Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right tail first)) 3
    _ = (2^3*x^27)*tail^3 := by ring
    _ ≤ (2^3*x^27)*(blockScale m)^8 := Nat.mul_le_mul_left _ cubed_tail
    _ ≤ (2^3*x^27)*((2*x)^2)^8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left last 8)
    _ = _ := by ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.shifted_cubed_modulus
