module
prelude
public import Init.Omega
public import Init.Data.List.Lemmas

@[expose] public section

/-! A counting consequence of the uniform five-primary estimate for A154258. -/

namespace SunA154258.Quinary

def occupied : List Nat → Nat
  | [] => 0
  | x :: xs => if x = 0 then occupied xs else occupied xs + 1

theorem sum_le_capacity {cap : Nat} {xs : List Nat}
    (h : ∀ x ∈ xs, x ≤ cap) : xs.sum ≤ occupied xs * cap := by
  induction xs with
  | nil => simp [occupied]
  | cons x xs ih =>
    have hx : x ≤ cap := h x (by simp)
    have ht : xs.sum ≤ occupied xs * cap :=
      ih (fun y hy => h y (by simp [hy]))
    cases x with
    | zero => simpa [occupied] using ht
    | succ k => simpa [occupied, Nat.add_mul, Nat.add_comm] using Nat.add_le_add hx ht

/-- The computed surviving density forces at least six occupied coarse cells. -/
theorem six_first_digit_pairs {cap : Nat} {counts : List Nat} (hc : 0 < cap)
    (h : ∀ x ∈ counts, x ≤ cap)
    (mass : 945152969694934163780 * (25 * cap) ≤ 4722366482869645213696 * counts.sum) :
    6 ≤ occupied counts := by
  have bound := sum_le_capacity h
  apply Classical.byContradiction
  intro few
  have small : occupied counts ≤ 5 := by omega
  have total : counts.sum ≤ 5 * cap := Nat.le_trans bound (Nat.mul_le_mul_right cap small)
  omega

/-- A gain of 633/15625 on the same grid forces a seventh occupied cell. -/
theorem seven_first_digit_pairs {cap : Nat} {counts : List Nat} (hc : 0 < cap)
    (h : ∀ x ∈ counts, x ≤ cap)
    (mass : (945152969694934163780 * 15625 + 633 * 4722366482869645213696) * (25 * cap)
        ≤ (4722366482869645213696 * 15625) * counts.sum) :
    7 ≤ occupied counts := by
  have bound := sum_le_capacity h
  apply Classical.byContradiction
  intro few
  have small : occupied counts ≤ 6 := by omega
  have total : counts.sum ≤ 6 * cap := Nat.le_trans bound (Nat.mul_le_mul_right cap small)
  omega

#print axioms six_first_digit_pairs
#print axioms seven_first_digit_pairs
end SunA154258.Quinary
