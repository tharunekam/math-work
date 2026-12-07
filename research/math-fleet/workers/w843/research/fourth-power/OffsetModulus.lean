import OffsetBudget
import FourthArithmetic

namespace Fleet687.Bonferroni

open Finset Nat

/-- A constant modulus for the final finite block, uniform in the lattice offset. -/
def bottomWheelCost : ℕ := ((2:ℕ)^326)^(2*(2^326+1))

def offsetCap (x c m j : ℕ) : ℕ :=
  if j<m then min x (offsetEnd c m j) else min x (2^c)

theorem offset_modulus (x c m : ℕ) (large : 14≤m) (small : c≤326) :
    (2*x*∏ j ∈ range (m+1),(offsetCap x c m j)^(2*offsetOrder c m j))^384 ≤
      (2*bottomWheelCost*x)^384*(offsetEnd c m 0)^871 := by
  let E := ∑ j ∈ range m,(2*sixthOrder .high j)*2^(m-j)
  let P := ∏ j ∈ range m,(offsetCap x c m j)^(2*offsetOrder c m j)
  have weighted : P ≤ 2^(c*E) := by
    calc
      P ≤ ∏ j ∈ range m,(2:ℕ)^(c*((2*sixthOrder .high j)*2^(m-j))) := by
        apply prod_le_prod'
        intro j member
        have early := mem_range.mp member
        simp only [offsetCap,offsetOrder,if_pos early]
        calc
          _ ≤ (offsetEnd c m j)^(2*sixthOrder .high j) := Nat.pow_le_pow_left (min_le_right ..) _
          _ = _ := by unfold offsetEnd; rw [←pow_mul]; congr 1; ring
      _ = 2^(∑ j ∈ range m,c*((2*sixthOrder .high j)*2^(m-j))) := prod_pow_eq_pow_sum ..
      _ = _ := by rw [←mul_sum]
  have coeff : 384*E ≤ 871*2^m := sixth_exponents .high m (by omega)
  have full : P^384 ≤ (offsetEnd c m 0)^871 := by
    calc
      _ ≤ (2^(c*E))^384 := Nat.pow_le_pow_left weighted _
      _ = 2^(c*(384*E)) := by rw [←pow_mul]; congr 1; ring
      _ ≤ 2^(c*(871*2^m)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left c coeff)
      _ = _ := by unfold offsetEnd; rw [Nat.sub_zero,←pow_mul]; congr 1; ring
  let Z := (offsetCap x c m m)^(2*offsetOrder c m m)
  have bottom : Z ≤ bottomWheelCost := by
    have bound : 2^c ≤ (2:ℕ)^326 := Nat.pow_le_pow_right (by decide) small
    dsimp only [Z,offsetCap,offsetOrder]
    rw [if_neg (Nat.lt_irrefl m)]
    exact (Nat.pow_le_pow_left ((min_le_right ..).trans bound) _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega : 2*(2^c+1)≤2*(2^326+1)))
  rw [prod_range_succ]
  change (2*x*(P*Z))^384 ≤ _
  calc
    _ ≤ (2*x*(P*bottomWheelCost))^384 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bottom)) _
    _ = (2*bottomWheelCost*x)^384*P^384 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ full

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.offset_modulus
