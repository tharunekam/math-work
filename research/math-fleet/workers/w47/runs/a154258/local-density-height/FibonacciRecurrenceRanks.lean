import Mathlib

namespace A154258.RecurrenceRanks

variable {K : Type*} [Field K]

/-- Advancing any Fibonacci recurrence from its current state. -/
theorem advance_pair (u : ℕ → K) (rec : ∀ n, u (n+2)=u n+u (n+1)) (j h : ℕ) :
    u (j+h)=((Nat.fib (h+1):K)-(Nat.fib h:K))*u j+(Nat.fib h:K)*u (j+1) ∧
    u (j+h+1)=(Nat.fib h:K)*u j+(Nat.fib (h+1):K)*u (j+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hf : (Nat.fib (h+2):K)=(Nat.fib h:K)+(Nat.fib (h+1):K) := by
      rw [Nat.fib_add_two (n := h), Nat.cast_add]
    constructor
    · change u (j+h+1)=((Nat.fib (h+2):K)-(Nat.fib (h+1):K))*u j+
        (Nat.fib (h+1):K)*u (j+1)
      rw [ih.2,hf]
      ring
    · change u (j+h+2)=(Nat.fib (h+1):K)*u j+(Nat.fib (h+2):K)*u (j+1)
      rw [rec (j+h),ih.1,ih.2,hf]
      ring

/-- Two zeros of a primitive recurrence force the displacement into a Fibonacci rank class. -/
theorem two_zeros_force_fibonacci_zero (u : ℕ → K) (rec : ∀ n, u (n+2)=u n+u (n+1))
    (j h : ℕ) (zero_now : u j=0) (next_nonzero : u (j+1)≠0)
    (zero_later : u (j+h+1)=0) : (Nat.fib (h+1):K)=0 := by
  have e := (advance_pair u rec j h).2
  rw [zero_now,mul_zero,zero_add,zero_later] at e
  exact (mul_eq_zero.mp e.symm).resolve_right next_nonzero

theorem zeros_at_fibonacci_displacements (u : ℕ → K) (rec : ∀ n, u (n+2)=u n+u (n+1))
    (j h : ℕ) (zero_now : u j=0) (next_nonzero : u (j+1)≠0) :
    u (j+h+1)=0 ↔ (Nat.fib (h+1):K)=0 := by
  refine ⟨two_zeros_force_fibonacci_zero u rec j h zero_now next_nonzero, ?_⟩
  intro hz
  rw [(advance_pair u rec j h).2,zero_now,hz]
  ring

end A154258.RecurrenceRanks
