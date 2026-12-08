import Mathlib.Algebra.BigOperators.Group.List.Basic
import Lean.Elab.Tactic.Omega

namespace E1052.SpareBudget

/-- Sum the valuation and cofactor bit-charge assigned to each remaining simple prime. -/
def charge : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (valuation, bits) :: xs => valuation + bits + charge xs

theorem charge_le_twice (xs : List (ℕ × ℕ)) (e : ℕ)
    (h : ∀ x ∈ xs, x.1 ≤ e ∧ x.2 ≤ e) :
    charge xs ≤ (2 * e) * xs.length := by
  induction xs with
  | nil => simp [charge]
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    obtain ⟨ha, hb⟩ := h (a, b) (by simp)
    have ht : charge xs ≤ (2 * e) * xs.length := by
      apply ih
      intro y hy
      exact h y (List.mem_cons_of_mem (a, b) hy)
    change a + b + charge xs ≤ (2 * e) * (xs.length + 1)
    rw [Nat.mul_succ]
    change a ≤ e at ha
    change b ≤ e at hb
    omega

/-- A 63-bit named factor can replace an unassigned factor without increasing its budget. -/
theorem moving_named (k t e : ℕ) (he : 63 ≤ e) :
    126 * k + (2 * e) * t ≤ (2 * e) * (k + t) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right k (by omega : 126 ≤ 2 * e)) _

/-- The dyadic shortfall forces some remaining valuation or cofactor bit-charge past e. -/
theorem extra_charge_large (xs : List (ℕ × ℕ)) (base e : ℕ)
    (required : 3329 ≤ base + charge xs)
    (budget : base + (2 * e) * xs.length ≤ 3328) :
    ∃ x ∈ xs, e < x.1 ∨ e < x.2 := by
  by_contra absent
  have hall : ∀ x ∈ xs, x.1 ≤ e ∧ x.2 ≤ e := by
    intro x hx
    constructor
    · apply Nat.le_of_not_gt
      intro h
      exact absent ⟨x, hx, Or.inl h⟩
    · apply Nat.le_of_not_gt
      intro h
      exact absent ⟨x, hx, Or.inr h⟩
  have h := charge_le_twice xs e hall
  omega

end E1052.SpareBudget
