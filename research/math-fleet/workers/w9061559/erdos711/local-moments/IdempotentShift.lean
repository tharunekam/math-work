prelude
import Init.Data.Nat.Dvd
import Init.NotationExtra
import Init.RCases

namespace Erdos711.Idempotent

/-- If m is idempotent modulo the common period and d divides that
period, every hit m+y for d gives a divisor of the small number y(y+1). -/
theorem divisorOfSlot {m y period d : Nat}
    (idempotent : ∃ t : Nat, m*m = m + period*t)
    (row : d ∣ period) (hit : d ∣ m+y) : d ∣ y*(y+1) := by
  obtain ⟨t, ht⟩ := idempotent
  have identity : y*(y+1) + (m+y)*m = (m+y)*(y+1) + period*t := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, ht, Nat.mul_comm y m,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  apply (Nat.dvd_add_iff_left (Nat.dvd_trans hit (Nat.dvd_mul_right _ m))).mpr
  rw [identity]
  exact Nat.dvd_add (Nat.dvd_trans hit (Nat.dvd_mul_right _ (y+1)))
    (Nat.dvd_trans row (Nat.dvd_mul_right _ t))

#print axioms divisorOfSlot
end Erdos711.Idempotent
