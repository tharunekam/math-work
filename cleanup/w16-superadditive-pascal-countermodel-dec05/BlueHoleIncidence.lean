import Mathlib

namespace Erdos77BlueHole

theorem incidence_count_bound (m n b c : ℕ) (a : Fin m → Fin n → ℕ)
    (hrow : ∀ i, b ≤ ∑ j, a i j)
    (hcol : ∀ j, (∑ i, a i j) ≤ c) :
    m * b ≤ n * c := by
  classical
  calc
    m * b = ∑ _i : Fin m, b := by simp
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, a i j :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = ∑ j : Fin n, ∑ i : Fin m, a i j := Finset.sum_comm
    _ ≤ ∑ _j : Fin n, c := Finset.sum_le_sum fun j _ => hcol j
    _ = n * c := by simp

theorem iterated_retention (f : ℕ → ℕ) (a b : ℕ)
    (h : ∀ k, a * f k ≤ b * f (k + 1)) (k : ℕ) :
    a ^ k * f 0 ≤ b ^ k * f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      a ^ (k + 1) * f 0 = a * (a ^ k * f 0) := by
        rw [pow_succ]
        ac_rfl
      _ ≤ a * (b ^ k * f k) := Nat.mul_le_mul_left a ih
      _ = b ^ k * (a * f k) := by ac_rfl
      _ ≤ b ^ k * (b * f (k + 1)) := Nat.mul_le_mul_left (b ^ k) (h k)
      _ = b ^ (k + 1) * f (k + 1) := by rw [pow_succ]; ac_rfl

#print axioms incidence_count_bound
#print axioms iterated_retention

end Erdos77BlueHole
