module

prelude
public import SumBands
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section
namespace A154258.Porosity

/-- Consecutive Fibonacci values, starting at (0,1). -/
def fibPair : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => ((fibPair n).2,(fibPair n).1+(fibPair n).2)

def fibonacci (n : Nat) : Nat := (fibPair n).1

theorem fibonacci_zero : fibonacci 0=0 := rfl
theorem fibonacci_one : fibonacci 1=1 := rfl
theorem fibonacci_rec (n : Nat) : fibonacci (n+2)=fibonacci n+fibonacci (n+1) := rfl

/-- The nonnegative Fibonacci recurrence itself implies two-step doubling. -/
theorem recurrence_doubles (f : Nat → Nat) (hz : f 0=0)
    (rec : ∀ i, f (i+2)=f i+f (i+1)) : Doubles f := by
  have step (i : Nat) : f i ≤ f (i+1) := by
    cases i with
    | zero => rw [hz]; exact Nat.zero_le _
    | succ i =>
      change f (i+1) ≤ f (i+2)
      rw [rec i]
      exact Nat.le_add_left _ _
  refine ⟨?_,?_⟩
  · intro i j hij
    induction hij with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (step _)
  · intro i
    have h := step i
    rw [rec i]
    omega

theorem square_doubles {f : Nat → Nat} (h : Doubles f) : Doubles (fun i => f i^2) := by
  refine ⟨fun hle => Nat.pow_le_pow_left (h.mono hle) 2,?_⟩
  intro i
  have hmul := Nat.mul_le_mul (h.grow i) (h.mono (Nat.le_add_right i 2))
  rw [Nat.mul_assoc] at hmul
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using hmul

/-- Each sufficiently long local window has a proportional subinterval where
every Fibonacci–square-Fibonacci representation has large first summand. -/
theorem fibonacci_large_complement_interval (Y H : Nat) (base : 4096 ≤ H)
    (locality : H ≤ Y) :
    ∃ a, Y ≤ a ∧ a+H/4096 ≤ Y+H ∧ ∀ n, a ≤ n → n ≤ a+H/4096 →
      ∀ p i j, p+fibonacci i+fibonacci j^2=n → H/4096 < p :=
  let h := recurrence_doubles fibonacci fibonacci_zero fibonacci_rec
  large_complement_interval h (square_doubles h) Y H base locality

end A154258.Porosity

#print axioms A154258.Porosity.recurrence_doubles
#print axioms A154258.Porosity.square_doubles
#print axioms A154258.Porosity.fibonacci_large_complement_interval
