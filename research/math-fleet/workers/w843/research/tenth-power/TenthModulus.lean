import BlockShiftedRanks
import BlockNineteen

/-! Truncating the first three prime blocks at order two reduces the total
exponent of the CRT moduli while preserving every exceptional factor. -/

namespace Fleet687.Bonferroni

open Finset Nat

def tenthOrder (j : ℕ) : ℕ := if j < 3 then 1 else shiftedOrder j

theorem tenth_tail_exponents (m : ℕ) (hm : 3 ≤ m) :
    let E := ((range m).erase 0).erase 1
    6*(∑ j ∈ E, (2*tenthOrder j)*2^(m-j)) ≤ 13*2^m := by
  let E := ((range m).erase 0).erase 1
  have two : 2 ∈ E := by
    apply mem_erase.mpr
    refine ⟨by decide, mem_erase.mpr ⟨by decide, mem_range.mpr ?_⟩⟩
    omega
  have common : (∑ j ∈ E.erase 2, (2*tenthOrder j)*2^(m-j)) =
      ∑ j ∈ E.erase 2, (2*shiftedOrder j)*2^(m-j) := by
    apply sum_congr rfl
    intro j inside
    have hj2 := (mem_erase.mp inside).1
    have hj1 := (mem_erase.mp (mem_erase.mp inside).2).1
    have hj0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp inside).2).2).1
    rw [tenthOrder, if_neg (by omega)]
  have before := sum_erase_add E (fun j => (2*shiftedOrder j)*2^(m-j)) two
  have after := sum_erase_add E (fun j => (2*tenthOrder j)*2^(m-j)) two
  rw [common] at after
  change (∑ j ∈ E.erase 2, (2*shiftedOrder j)*2^(m-j)) + 4*2^(m-2) = _ at before
  change (∑ j ∈ E.erase 2, (2*shiftedOrder j)*2^(m-j)) + 2*2^(m-2) = _ at after
  have old : 3*(∑ j ∈ E, (2*shiftedOrder j)*2^(m-j)) ≤ 8*2^m :=
    shifted_tail_exponents m (by omega)
  have factor : (2 : ℕ)^m = 4*2^(m-2) := by
    calc _ = 2^((m-2)+2) := congrArg (fun k : ℕ => 2^k) (by omega)
         _ = 4*2^(m-2) := by rw [pow_add]; ring
  change 6*(∑ j ∈ E, (2*tenthOrder j)*2^(m-j)) ≤ 13*2^m
  omega

theorem tenth_sixth_modulus (x m : ℕ) (hm : 3 ≤ m) (cap : ℕ → ℕ)
    (below_x : ∀ j < m, cap j ≤ x)
    (scale : ∀ j < m, cap j ≤ 2^(2^(m-j)))
    (last : blockScale m ≤ (2*x)^2) :
    (2*x*(∏ j ∈ range m, (cap j)^(2*tenthOrder j)))^6 ≤ 2^32*x^56 := by
  let E := ((range m).erase 0).erase 1
  let A := ∑ j ∈ E, (2*tenthOrder j)*2^(m-j)
  let tail := ∏ j ∈ E, (cap j)^(2*tenthOrder j)
  have zero : 0 ∈ range m := mem_range.mpr (by omega)
  have one : 1 ∈ (range m).erase 0 :=
    mem_erase.mpr ⟨by decide, mem_range.mpr (by omega)⟩
  have linear_tail : tail ≤ 2^A := by
    calc
      _ ≤ ∏ j ∈ E, (2 : ℕ)^((2*tenthOrder j)*2^(m-j)) := by
        apply prod_le_prod'
        intro j member
        have within := mem_range.mp (mem_erase.mp (mem_erase.mp member).2).2
        calc
          _ ≤ (2^(2^(m-j)))^(2*tenthOrder j) :=
            Nat.pow_le_pow_left (scale j within) _
          _ = _ := by rw [← pow_mul, Nat.mul_comm (2^(m-j))]
      _ = _ := prod_pow_eq_pow_sum ..
  have sixth_tail : tail^6 ≤ (blockScale m)^13 := by
    calc
      _ ≤ (2^A)^6 := Nat.pow_le_pow_left linear_tail 6
      _ = 2^(6*A) := by rw [← pow_mul, Nat.mul_comm A]
      _ ≤ 2^(13*2^m) := Nat.pow_le_pow_right (by decide) (tenth_tail_exponents m hm)
      _ = (blockScale m)^13 := by unfold blockScale; rw [← pow_mul, Nat.mul_comm]
  have product_eq : (∏ j ∈ range m, (cap j)^(2*tenthOrder j)) =
      (cap 0)^2*(cap 1)^2*tail := by
    rw [← prod_erase_mul (range m) (fun j => (cap j)^(2*tenthOrder j)) zero,
      ← prod_erase_mul ((range m).erase 0) (fun j => (cap j)^(2*tenthOrder j)) one]
    change (tail*(cap 1)^2)*(cap 0)^2 = (cap 0)^2*(cap 1)^2*tail
    ring
  have first : (cap 0)^2*(cap 1)^2 ≤ x^4 := by
    calc
      _ ≤ x^2*x^2 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (below_x 0 (by omega)) 2)
        (Nat.pow_le_pow_left (below_x 1 (by omega)) 2)
      _ = _ := by ring
  rw [product_eq]
  calc
    _ ≤ (2*x*(x^4*tail))^6 := Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right tail first)) 6
    _ = (2^6*x^30)*tail^6 := by ring
    _ ≤ (2^6*x^30)*(blockScale m)^13 := Nat.mul_le_mul_left _ sixth_tail
    _ ≤ (2^6*x^30)*((2*x)^2)^13 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left last 13)
    _ = _ := by ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.tenth_tail_exponents
#print axioms Fleet687.Bonferroni.tenth_sixth_modulus
