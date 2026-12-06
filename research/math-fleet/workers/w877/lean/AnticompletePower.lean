import AnticompleteOrder
import C4PentagonPackingPower

/-! A polynomial saving in the anticomplete packing size gives a polynomial
saving in the order of a four-cycle-free graph. -/

namespace Erdos159Research

open SimpleGraph
open PentagonCorona

/-- If every anticomplete packing has length at most b and b ≤ K α^(1−η),
then the order exponent has saving min(1/2,2η). -/
theorem order_power_of_anticomplete_packing_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ) (K η : ℝ)
    (hK : 0 ≤ K) (hη : 0 < η) (ha : 1 ≤ G.indepNum)
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (hpack : ∀ P : List (Copy (cycleGraph 5) G),
      P.Pairwise (fun f g => ∀ i, outsidePentagon G f (g i)) → P.length ≤ b)
    (hb : (b : ℝ) ≤ K * (G.indepNum : ℝ) ^ (1 - η)) :
    0 < min (1 / 2 : ℝ) (2 * η) ∧
      (Fintype.card V : ℝ) ≤ (400 * K ^ 2 + 16) *
        (G.indepNum : ℝ) ^ (2 - min (1 / 2 : ℝ) (2 * η)) := by
  refine ⟨lt_min (by norm_num) (by linarith), ?_⟩
  let a := G.indepNum
  let F := a * (Nat.sqrt (2 * a - 1) + 2)
  have orderNat : Fintype.card V ≤ 400 * b ^ 2 + 4 * F :=
    order_le_of_anticomplete_packing_bound G b h4 hpack
  have orderReal : (Fintype.card V : ℝ) ≤ 400 * (b : ℝ) ^ 2 + 4 * (F : ℝ) := by
    exact_mod_cast orderNat
  have remainder : (F : ℝ) ≤ 4 * (a : ℝ) ^ (3 / 2 : ℝ) :=
    pentagon_remainder_le_three_halves (a := a) (n := a) (t := F) ha le_rfl le_rfl
  have baseOne : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have squarePower : ((a : ℝ) ^ (1 - η)) ^ 2 = (a : ℝ) ^ ((1 - η) * 2) := calc
    _ = ((a : ℝ) ^ (1 - η)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    _ = _ := (Real.rpow_mul (Nat.cast_nonneg a) _ _).symm
  have small : (b : ℝ) ^ 2 ≤ K ^ 2 * (a : ℝ) ^ ((1 - η) * 2) := calc
    _ ≤ (K * (a : ℝ) ^ (1 - η)) ^ 2 :=
      (sq_le_sq₀ (Nat.cast_nonneg b)
        (mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg a) _))).mpr hb
    _ = _ := by rw [mul_pow, squarePower]
  let e : ℝ := 2 - min (1 / 2 : ℝ) (2 * η)
  have packPower : (a : ℝ) ^ ((1 - η) * 2) ≤ (a : ℝ) ^ e := by
    apply Real.rpow_le_rpow_of_exponent_le baseOne
    dsimp [e]
    linarith [min_le_right (1 / 2 : ℝ) (2 * η)]
  have remainderPower : (a : ℝ) ^ (3 / 2 : ℝ) ≤ (a : ℝ) ^ e := by
    apply Real.rpow_le_rpow_of_exponent_le baseOne
    dsimp [e]
    linarith [min_le_left (1 / 2 : ℝ) (2 * η)]
  have pack : (b : ℝ) ^ 2 ≤ K ^ 2 * (a : ℝ) ^ e :=
    small.trans (mul_le_mul_of_nonneg_left packPower (sq_nonneg K))
  change (Fintype.card V : ℝ) ≤ (400 * K ^ 2 + 16) * (a : ℝ) ^ e
  nlinarith only [orderReal, remainder, remainderPower, pack]

#print axioms Erdos159Research.order_power_of_anticomplete_packing_bound

end Erdos159Research
