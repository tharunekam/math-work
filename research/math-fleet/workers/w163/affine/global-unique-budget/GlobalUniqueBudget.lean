import Mathlib

namespace W163.GlobalUniqueBudget

def bitCount (b : Bool) : ℕ := if b then 1 else 0

theorem triangleDeficit (a b c : Bool) :
    3 * (bitCount a + bitCount b + bitCount c - 1) ≤
      2 * (bitCount a + bitCount b + bitCount c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem triangleDeficitDecomp (a b c : Bool) :
    bitCount a + bitCount b + bitCount c - 1 =
      bitCount (a && b) + bitCount (c && (a || b)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem globalCharge (d q s n1 l u : ℕ)
    (hq : q = s + n1) (hl : l + u ≤ n1)
    (hd : 60 * d ≤ 11 * (s + l)) :
    60 * d + 11 * u ≤ 11 * q := by omega

theorem fourCosts :
    (14 * (3/4 : ℚ) + 1/2) / 15 = 11 * 4 / 60 ∧
    (14 * (57/80 : ℚ) + 3/4) / 15 ≤ 11 * 4 / 60 := by
  norm_num

theorem fiveCosts :
    (14 * (23/25 : ℚ) + 3/4) / 15 ≤ 11 * 5 / 60 ∧
    (14 * (91/100 : ℚ) + 1) / 15 ≤ 11 * 5 / 60 := by
  norm_num

theorem sixCosts :
    (14 * (131/120 : ℚ) + 1) / 15 ≤ 11 * 6 / 60 ∧
    (14 * (259/240 : ℚ) + 5/4) / 15 ≤ 11 * 6 / 60 := by
  norm_num

#print axioms triangleDeficit
#print axioms triangleDeficitDecomp
#print axioms globalCharge
#print axioms fourCosts
#print axioms fiveCosts
#print axioms sixCosts
end W163.GlobalUniqueBudget
