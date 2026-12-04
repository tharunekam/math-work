import Std

namespace MathFleet.W28

/-- A denominator-cleared union bound for a finite prime tail. Any list of integers at
    least `p > 0` is allowed. Division by `p * qs.prod` gives
    `1 - ∏(1 - 1/q) ≤ length / p`, using exact rational arithmetic. -/
theorem euler_product_tail_bound (p : Nat) (hp : 0 < p) (qs : List Nat)
    (lower : ∀ q ∈ qs, p ≤ q) :
    p * qs.prod ≤ p * (qs.map (fun q => q - 1)).prod + qs.length * qs.prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have lower_head := lower q (by simp)
    have tail := ih (fun z hz => lower z (by simp [hz]))
    cases q with
    | zero => omega
    | succ u =>
      let D := qs.prod
      let N := (qs.map (fun z => z - 1)).prod
      let k := qs.length
      change p * D ≤ p * N + k * D at tail
      change p * ((u + 1) * D) ≤ p * (u * N) + (k + 1) * ((u + 1) * D)
      calc
        p * ((u + 1) * D) = u * (p * D) + p * D := by rw [Nat.succ_mul, Nat.mul_add]; ac_rfl
        _ ≤ u * (p * N + k * D) + (u + 1) * D :=
          Nat.add_le_add (Nat.mul_le_mul_left u tail) (Nat.mul_le_mul_right D lower_head)
        _ = (p * (u * N) + u * (k * D)) + (u + 1) * D := by rw [Nat.mul_add]; ac_rfl
        _ ≤ (p * (u * N) + (u + 1) * (k * D)) + (u + 1) * D :=
          Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.mul_le_mul_right (k * D) (Nat.le_succ u)) _) _
        _ = p * (u * N) + (k + 1) * ((u + 1) * D) := by rw [Nat.succ_mul k]; ac_rfl

end MathFleet.W28
