import Mathlib

/-! Rule 30 in a coordinate frame that moves one site right per tick.
Bit zero is arbitrary. The two missing right neighbors are white. -/

namespace W51.Rewind

abbrev Row := ℕ → Bool

def step (a : Row) : Row
  | 0 => a 0
  | 1 => xor (a 1) (a 0)
  | j + 2 => xor (a (j + 2)) (a (j + 1) || a j)

def back (a : Row) : Row
  | 0 => a 0
  | 1 => xor (a 1) (a 0)
  | j + 2 => xor (a (j + 2)) (back a (j + 1) || back a j)

private theorem undo (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private theorem diff (a b c : Bool) : xor (xor a c) (xor b c) = xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem same (a b c : Bool) (h : xor a b = xor b c) : a = c := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

theorem step_local (a b : Row) (d : ℕ) (h : ∀ j ≤ d, a j = b j) :
    step a d = step b d := by
  cases d with
  | zero => exact h 0 (by omega)
  | succ d =>
    cases d with
    | zero =>
      change xor (a 1) (a 0) = xor (b 1) (b 0)
      rw [h 1 (by omega), h 0 (by omega)]
    | succ j =>
      change xor (a (j + 2)) (a (j + 1) || a j) = xor (b (j + 2)) (b (j + 1) || b j)
      rw [h (j + 2) (by omega), h (j + 1) (by omega), h j (by omega)]

theorem back_local (a b : Row) (d : ℕ) (h : ∀ j ≤ d, a j = b j) :
    back a d = back b d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => exact h 0 (by omega)
    | succ d =>
      cases d with
      | zero =>
        change xor (a 1) (a 0) = xor (b 1) (b 0)
        rw [h 1 (by omega), h 0 (by omega)]
      | succ j =>
        change xor (a (j + 2)) (back a (j + 1) || back a j) =
          xor (b (j + 2)) (back b (j + 1) || back b j)
        rw [h (j + 2) (by omega),
          ih (j + 1) (by omega) (fun k hk => h k (by omega)),
          ih j (by omega) (fun k hk => h k (by omega))]

theorem step_back (a : Row) : step (back a) = a := by
  funext d
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => exact undo _ _
    | succ j => exact undo _ _

theorem back_step (a : Row) : back (step a) = a := by
  funext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => rfl
    | succ d =>
      cases d with
      | zero => exact undo _ _
      | succ j =>
        change xor (xor (a (j + 2)) (a (j + 1) || a j))
          (back (step a) (j + 1) || back (step a) j) = a (j + 2)
        rw [ih (j + 1) (by omega), ih j (by omega)]
        exact undo _ _

theorem steps_local (n : ℕ) (a b : Row) (d : ℕ) (h : ∀ j ≤ d, a j = b j) :
    (step^[n]) a d = (step^[n]) b d := by
  induction n generalizing a b d with
  | zero => exact h d (Nat.le_refl _)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_local _ _ d (fun j hj => ih a b j (fun k hk => h k (by omega)))

private theorem step_difference (a b : Row) (d : ℕ) (h : ∀ j < d, a j = b j) :
    xor (step a d) (step b d) = xor (a d) (b d) := by
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero =>
      change xor (xor (a 1) (a 0)) (xor (b 1) (b 0)) = _
      rw [h 0 (by omega)]
      exact diff _ _ _
    | succ j =>
      change xor (xor (a (j + 2)) (a (j + 1) || a j))
        (xor (b (j + 2)) (b (j + 1) || b j)) = _
      rw [h (j + 1) (by omega), h j (by omega)]
      exact diff _ _ _

theorem steps_difference (n : ℕ) (a b : Row) (d : ℕ) (h : ∀ j < d, a j = b j) :
    xor ((step^[n]) a d) ((step^[n]) b d) = xor (a d) (b d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (step_difference _ _ d (fun j hj =>
      steps_local n a b j (fun k hk => h k (by omega)))).trans ih

/-- Every prefix through depth d returns after 2^d ticks, uniformly over
the initial prefix and all higher bits. -/
theorem step_pow_two (d : ℕ) (a : Row) (j : ℕ) (hj : j ≤ d) :
    (step^[2^d]) a j = a j := by
  induction d generalizing a j with
  | zero =>
    have hzero : j = 0 := by omega
    subst j
    rfl
  | succ d ih =>
    rw [pow_succ, Nat.mul_two, Function.iterate_add_apply]
    by_cases small : j ≤ d
    · exact (ih ((step^[2^d]) a) j small).trans (ih a j small)
    · have htop : j = d + 1 := by omega
      subst j
      have hx := steps_difference (2^d) ((step^[2^d]) a) a (d + 1)
        (fun i hi => ih a i (by omega))
      exact same _ _ _ hx

private theorem le_pow (d : ℕ) : d ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hpos : 0 < 2^d := by positivity
    rw [pow_succ]
    omega

/-- Evaluate a dyadic return from a row known at time d by rewinding d
ordinary triangular ticks. -/
theorem dyadic_rewind (d : ℕ) (a : Row) :
    (step^[2^d - d]) a d = (back^[d]) a d := by
  have inv : (step^[d]) ((back^[d]) a) = a :=
    (show Function.LeftInverse step back from step_back).iterate d a
  have h := step_pow_two d ((back^[d]) a) d (Nat.le_refl _)
  have decomp : 2^d = (2^d - d) + d := by have := le_pow d; omega
  rw [decomp, Function.iterate_add_apply, inv] at h
  exact h

#print axioms back_step
#print axioms step_back
#print axioms step_local
#print axioms back_local
#print axioms steps_difference
#print axioms step_pow_two
#print axioms dyadic_rewind

end W51.Rewind
