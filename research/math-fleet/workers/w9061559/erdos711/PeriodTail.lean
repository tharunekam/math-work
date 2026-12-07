prelude
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Power2
import Init.Omega

namespace Erdos711Period

def total (xs : List α) (w : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => w x + total rest w

theorem total_le {v w : α → Nat} (xs : List α) (h : ∀ x ∈ xs, v x ≤ w x) :
    total xs v ≤ total xs w := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem member_le_total (xs : List α) (w : α → Nat) {x : α} (hx : x ∈ xs) :
    w x ≤ total xs w := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hy) (Nat.le_add_left _ _)

theorem total_zero (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [total] using ih

theorem total_add (xs : List α) (v w : α → Nat) :
    total xs (fun x => v x + w x) = total xs v + total xs w := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih, Nat.add_left_comm, Nat.add_comm]

theorem total_mul (xs : List α) (v : α → Nat) (b : Nat) :
    total xs (fun x => v x * b) = total xs v * b := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_mul]

theorem total_const (xs : List α) (b : Nat) :
    total xs (fun _ => b) = xs.length * b := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_mul, Nat.add_comm]

theorem total_comm (xs : List α) (ys : List β) (v : α → β → Nat) :
    total xs (fun x => total ys (v x)) = total ys (fun y => total xs (fun x => v x y)) := by
  induction xs with
  | nil => simp [total, total_zero]
  | cons x xs ih => simp [total, total_add, ih]

/-- Count bad shifts using a high-degree slot and the moment bound at each slot.
Each entry of shifts has equal mass. Repeated entries in either list are allowed. -/
theorem period_tail (shifts : List α) (slots : List β) (bad : α → Bool)
    (degree : α → β → Nat) (b k moment : Nat)
    (overloaded : ∀ x ∈ shifts, bad x = true → ∃ j ∈ slots, b ≤ degree x j)
    (column : ∀ j ∈ slots, total shifts (fun x => (degree x j)^k) ≤ moment) :
    total shifts (fun x => if bad x then 1 else 0) * b^k ≤ slots.length * moment := by
  calc
    _ = total shifts (fun x => (if bad x then 1 else 0) * b^k) := (total_mul _ _ _).symm
    _ ≤ total shifts (fun x => total slots (fun j => (degree x j)^k)) := by
      apply total_le
      intro x hx
      cases hb : bad x with
      | false => simp
      | true =>
        obtain ⟨j,hj,large⟩ := overloaded x hx hb
        simpa using Nat.le_trans (Nat.pow_le_pow_left large k)
          (member_le_total slots (fun t => (degree x t)^k) hj)
    _ = total slots (fun j => total shifts (fun x => (degree x j)^k)) := total_comm _ _ _
    _ ≤ total slots (fun _ => moment) := total_le _ column
    _ = _ := total_const _ _

#print axioms period_tail
end Erdos711Period
