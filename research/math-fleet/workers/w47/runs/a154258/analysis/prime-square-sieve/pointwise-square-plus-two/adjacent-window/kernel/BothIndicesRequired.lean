import AdjacentCertificate

namespace SunA154258.SquareCertificate

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem ordinary_table :
    ∀ i : Fin 24, ¬ Nat.Prime (38810 - Nat.fastFib i.val) := by decide +kernel

private theorem square_table :
    ∀ j : Fin 13, ¬ Nat.Prime (38810 - Nat.fastFib j.val ^ 2) := by decide +kernel

/-- With the squared Fibonacci value equal to one, no prime residual exists at m = 197. -/
theorem no_unit_square (p i : ℕ) (hp : p.Prime) : p + Nat.fib i + 1 ≠ 197 ^ 2 + 2 := by
  intro eq
  change p + Nat.fib i + 1 = 38811 at eq
  have hi : i < 24 := by
    by_contra! hi
    have mono : Nat.fib 24 ≤ Nat.fib i := Nat.fib_mono hi
    have large : 38810 < Nat.fib 24 := by decide +kernel
    omega
  have bad := ordinary_table ⟨i, hi⟩
  change ¬ Nat.Prime (38810 - Nat.fastFib i) at bad
  rw [Nat.fastFib_eq, show 38810 - Nat.fib i = p by omega] at bad
  exact bad hp

/-- With the ordinary Fibonacci value equal to one, no prime residual exists at m = 197. -/
theorem no_unit_ordinary (p j : ℕ) (hp : p.Prime) : p + 1 + Nat.fib j ^ 2 ≠ 197 ^ 2 + 2 := by
  intro eq
  change p + 1 + Nat.fib j ^ 2 = 38811 at eq
  have hj : j < 13 := by
    by_contra! hj
    have mono : Nat.fib 13 ^ 2 ≤ Nat.fib j ^ 2 := Nat.pow_le_pow_left (Nat.fib_mono hj) 2
    have large : 38810 < Nat.fib 13 ^ 2 := by decide +kernel
    omega
  have bad := square_table ⟨j, hj⟩
  change ¬ Nat.Prime (38810 - Nat.fastFib j ^ 2) at bad
  rw [Nat.fastFib_eq, show 38810 - Nat.fib j ^ 2 = p by omega] at bad
  exact bad hp

/-- Every representation at this prime root uses two Fibonacci values strictly larger than one. -/
theorem both_fibonacci_values_required {p i j : ℕ} (hp : p.Prime) (hi : 1 < i) (hj : 1 < j)
    (eq : p + Nat.fib i + Nat.fib j ^ 2 = 197 ^ 2 + 2) :
    1 < Nat.fib i ∧ 1 < Nat.fib j := by
  have ipos := Nat.fib_pos.mpr (show 0 < i by omega)
  have jpos := Nat.fib_pos.mpr (show 0 < j by omega)
  have ni : Nat.fib i ≠ 1 := fun one => no_unit_ordinary p j hp (by simpa only [one] using eq)
  have nj : Nat.fib j ≠ 1 := fun one => no_unit_square p i hp (by simpa only [one, one_pow] using eq)
  omega

/-- The positive representation uses the prime 38783 and the two Fibonacci values 3 and 5. -/
theorem witness_at_197 : AdjacentRepresented 197 := by
  refine ⟨38783, 4, 5, by decide +kernel, by decide +kernel, by decide, by decide,
    Or.inl (by decide +kernel), by decide +kernel, by decide, by decide⟩

#print axioms both_fibonacci_values_required
#print axioms witness_at_197
end SunA154258.SquareCertificate
