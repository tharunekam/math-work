import Shared

namespace MathFleet.W406.MultiplierCut
open MathFleet.W114.ZeroThree

/-- In a zero-state successor, multiplying the old product by m−1 and
the old denominator by m reaches the terminal inequality precisely when
the current product gap, multiplied by m, is at most the old product. -/
theorem gap_iff (K D m : Nat) (hD : D ≤ K) (hm : 0 < m) :
    (m - 1) * K ≤ m * D ↔ m * (K - D) ≤ K := by
  have hs : (m - 1) * K + K = m * K := by
    calc
      (m - 1) * K + K = (m - 1 + 1) * K := by simp [Nat.add_mul]
      _ = m * K := by rw [Nat.sub_add_cancel hm]
  have hd : m * (K - D) + m * D = m * K := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hD]
  omega

/-- p is the product of the factors selected for one generated child.
The terminal threshold depends only on the parent product and the new
factor a*p−1. It is independent of the order or division of the factors. -/
theorem terminal_iff (p a D rest : Nat) (hp : 0 < p) (ha : 0 < a)
    (hD : D ≤ 6 * (p * rest)) :
    6 * ((a * p - 1) * rest) ≤ a * D ↔
      (a * p) * (6 * (p * rest) - D) ≤ 6 * (p * rest) := by
  rw [← gap_iff (6 * (p * rest)) D (a*p) hD (Nat.mul_pos ha hp)]
  have lhs : (a * p - 1) * (6 * (p * rest)) = p * (6 * ((a * p - 1) * rest)) := by ac_rfl
  have rhs : a * p * D = p * (a * D) := by ac_rfl
  rw [lhs, rhs, Nat.mul_le_mul_left_iff hp]

theorem valid_small_child (level p a D : Nat) (rest : List Nat)
    (hp : 0 < p) (ha : 0 < a) (hD : D ≤ 6 * (p * rest.prod))
    (hgap : (a * p) * (6 * (p * rest.prod) - D) ≤ 6 * (p * rest.prod)) :
    Valid (level + 1) (a * p - 1) (a * D) ((a * p - 1) :: rest) := by
  apply Valid.base
  exact (terminal_iff p a D rest.prod hp ha hD).2 hgap

#print axioms gap_iff
#print axioms terminal_iff
#print axioms valid_small_child

end MathFleet.W406.MultiplierCut
