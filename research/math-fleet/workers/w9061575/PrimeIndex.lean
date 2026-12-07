import OMAReductions.R_oeis_a257926_R1

namespace A257926Finite

open OMA.S_oeis_a257926

/-- Convert a certified strict prime count into the one-based index used by A257926. -/
theorem prime_at_of_count {index p : ℕ} (hp : p.Prime)
    (hcount : Nat.count Nat.Prime p = index - 1) : prime index = p := by
  unfold prime
  rw [← hcount]
  exact Nat.nth_count hp

end A257926Finite
