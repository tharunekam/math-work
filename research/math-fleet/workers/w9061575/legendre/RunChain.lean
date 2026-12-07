import Machine
import Check

namespace A257926Finite.Legendre.Machine

theorem run_add (small : ℕ → ℕ) (m n w : ℕ) :
    run small (m+n) w = run small n (run small m w) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.add_succ]
    change step small (run small (m+n) w) = step small (run small n (run small m w))
    rw [ih]

/-- Join independent fixed-size evaluations. A final absorbing result allows the
    last block to include extra copies of the halted state. -/
theorem chain {small : ℕ → ℕ} {table : ℕ → ℕ} (width units : ℕ)
    (h : ∀ j < units, run small width (table j) = table (j+1)) :
    run small (units*width) (table 0) = table units := by
  induction units with
  | zero => simp [run]
  | succ u ih =>
    rw [Nat.succ_mul, run_add, ih (fun j hj => h j (by omega))]
    exact h u (by omega)

end A257926Finite.Legendre.Machine
