import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

namespace E1052.AffineFactors

/-- Store the slope together with the offset subtracted from its product with r. -/
abbrev Factor := ℕ × ℕ

def leading : List Factor → ℕ
  | [] => 1
  | x :: xs => x.1 * leading xs

/-- Evaluation at r=t+1 written using only nonnegative factors. -/
def value (t : ℕ) : List Factor → ℕ
  | [] => 1
  | x :: xs => (x.1 * t + (x.1 - x.2)) * value t xs

def valid (xs : List Factor) : Prop :=
  ∀ x ∈ xs, 0 < x.2 ∧ x.2 < x.1

private theorem endpoint {t a b : ℕ} (hb : 0 < b) (hba : b < a) :
    a * t < a * t + (a - b) ∧ a * t + (a - b) < a * (t + 1) := by
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem lowerPositive {t : ℕ} (ht : 0 < t) (xs : List Factor) (h : valid xs) :
    0 < leading xs * t ^ xs.length := by
  induction xs with
  | nil => simp [leading]
  | cons x xs ih =>
    have hpos := h x List.mem_cons_self
    have tail : valid xs := fun y hy => h y (List.mem_cons_of_mem x hy)
    have : 0 < x.1 * t := Nat.mul_pos (lt_trans hpos.1 hpos.2) ht
    simpa only [leading, List.length_cons, pow_succ, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using (Nat.mul_pos this (ih tail))

theorem product_bracket {t : ℕ} (ht : 0 < t) (xs : List Factor)
    (h : valid xs) (hne : xs ≠ []) :
    leading xs * t ^ xs.length < value t xs ∧
      value t xs < leading xs * (t + 1) ^ xs.length := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have tail : valid xs := fun y hy => h y (List.mem_cons_of_mem x hy)
    have endpoints := endpoint (t := t) hx.1 hx.2
    by_cases empty : xs = []
    · subst xs
      simpa [leading, value] using endpoints
    · obtain ⟨lo, hi⟩ := ih tail empty
      have positive := lowerPositive ht xs tail
      have actualPos : 0 < value t xs := lt_trans positive lo
      have lower := Nat.mul_lt_mul_of_pos_right endpoints.1 positive
      have lowerTail := Nat.mul_le_mul_left (x.1 * t + (x.1 - x.2)) lo.le
      have upper := Nat.mul_lt_mul_of_pos_right endpoints.2 actualPos
      have upperTail := Nat.mul_le_mul_left (x.1 * (t + 1)) hi.le
      constructor
      · simpa only [leading, value, List.length_cons, pow_succ, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm] using (lt_of_lt_of_le lower lowerTail)
      · simpa only [leading, value, List.length_cons, pow_succ, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm] using (lt_of_lt_of_le upper upperTail)

/-- Every occupied simple supplier contributes one affine factor on a primary successor. -/
theorem doubled_predecessor_bracket {t H : ℕ} (ht : 0 < t) (hH : 0 < H)
    (e : ℕ) (xs : List Factor) (h : valid xs) (hne : xs ≠ []) :
    (2 * H * leading xs) * t ^ (e + xs.length) <
        2 * H * (t + 1) ^ e * value t xs - 1 ∧
    2 * H * (t + 1) ^ e * value t xs - 1 <
        (2 * H * leading xs) * (t + 1) ^ (e + xs.length) := by
  obtain ⟨lo, hi⟩ := product_bracket ht xs h hne
  have posPow : 0 < (t + 1) ^ e := Nat.pow_pos (Nat.succ_pos t)
  have powBound : t ^ e ≤ (t + 1) ^ e := Nat.pow_le_pow_left (Nat.le_succ t) e
  have gap := lt_of_le_of_lt
    (Nat.mul_le_mul_right (leading xs * t ^ xs.length) powBound)
    (Nat.mul_lt_mul_of_pos_left lo posPow)
  have high := Nat.mul_lt_mul_of_pos_left hi posPow
  have low2 := Nat.mul_lt_mul_of_pos_left gap hH
  have hi2 := Nat.mul_lt_mul_of_pos_left high hH
  rw [pow_add, pow_add]
  have lower :
      2 * (H * (t ^ e * (leading xs * t ^ xs.length))) <
        2 * (H * ((t+1) ^ e * value t xs)) - 1 := by omega
  have upper :
      2 * (H * ((t+1) ^ e * value t xs)) - 1 <
        2 * (H * ((t+1) ^ e * (leading xs * (t+1) ^ xs.length))) := by omega
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using And.intro lower upper

end E1052.AffineFactors
