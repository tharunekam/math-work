import Mathlib

namespace A154258.Diagonal

def fibZ (n : ℕ) : ℤ := Nat.fib n

def lucasZ (n : ℕ) : ℤ := 2 * fibZ (n+1) - fibZ n

def cassiniValue (n : ℕ) : ℤ :=
  fibZ (n+1)^2 - fibZ n * fibZ (n+1) - fibZ n^2

def shift (t c : ℕ) : ℤ := fibZ (2*t+c) + fibZ t^2

def normConstant (c : ℕ) : ℤ := 1+5*fibZ c-5*(-1:ℤ)^c

theorem fib_add_two (n : ℕ) : fibZ (n+2) = fibZ n + fibZ (n+1) := by
  exact_mod_cast (Nat.fib_add_two (n := n))

theorem fib_add_succ (i j : ℕ) :
    fibZ (i+j+1) = fibZ i*fibZ j + fibZ (i+1)*fibZ (j+1) := by
  exact_mod_cast Nat.fib_add i j

theorem fib_add_plain (i j : ℕ) :
    fibZ (i+j) = fibZ i*fibZ (j+1) + (fibZ (i+1)-fibZ i)*fibZ j := by
  cases j with
  | zero => simp [fibZ]
  | succ j =>
    change fibZ (i+j+1) = fibZ i*fibZ (j+2) + (fibZ (i+1)-fibZ i)*fibZ (j+1)
    rw [fib_add_succ, fib_add_two]
    ring

theorem cassini (t : ℕ) : cassiniValue t = (-1:ℤ)^t := by
  induction t with
  | zero => norm_num [cassiniValue, fibZ]
  | succ t ih =>
    unfold cassiniValue at ih ⊢
    change fibZ (t+2)^2 - fibZ (t+1)*fibZ (t+2) - fibZ (t+1)^2 = (-1:ℤ)^(t+1)
    rw [fib_add_two, pow_succ]
    linear_combination -ih

theorem fib_double (t : ℕ) : fibZ (2*t) = fibZ t*(2*fibZ (t+1)-fibZ t) := by
  rw [two_mul, fib_add_plain]
  ring

theorem fib_double_succ (t : ℕ) : fibZ (2*t+1) = fibZ t^2 + fibZ (t+1)^2 := by
  rw [two_mul, fib_add_succ]
  ring

private theorem norm_algebra (t c : ℕ) :
    (5*shift t c + 2*cassiniValue t)^2 -
      5*(fibZ (2*t)+lucasZ (2*t+c))^2 =
      4*(1+5*fibZ c-5*cassiniValue c)*(cassiniValue t)^2 := by
  unfold shift lucasZ cassiniValue
  rw [fib_add_succ (2*t) c, fib_add_plain (2*t) c, fib_double t, fib_double_succ t]
  ring

/-- The actual Fibonacci shifts on a whole diagonal lie on one fixed conic. -/
theorem diagonal_conic (t c : ℕ) :
    (5*shift t c + 2*(-1:ℤ)^t)^2 - 5*(fibZ (2*t)+lucasZ (2*t+c))^2 =
      4*normConstant c := by
  have sign_sq : (cassiniValue t)^2 = 1 := by
    rw [cassini, ← pow_mul, Nat.mul_comm t 2, pow_mul]
    norm_num
  have h := norm_algebra t c
  rw [sign_sq, mul_one, cassini t, cassini c] at h
  exact h

theorem normConstant_nonzero (c : ℕ) : normConstant c ≠ 0 := by
  unfold normConstant
  omega

end A154258.Diagonal
