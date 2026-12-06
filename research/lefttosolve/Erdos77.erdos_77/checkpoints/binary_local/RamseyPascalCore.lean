prelude
import Init.Omega

namespace Erdos77Pascal

/-- The binomial identities used by the two-strip comparison. -/
structure Triangle where
  entry : Nat → Nat → Nat
  zero : ∀ n, entry n 0 = 1
  diagonal : ∀ n, entry n n = 1
  next : ∀ n k, entry (n+1) (k+1) = entry n k + entry n (k+1)
  monotone : ∀ k x y, x ≤ y → entry x k ≤ entry y k

private def boundary (T : Triangle) (n a b : Nat) : Nat :=
  T.entry (n+a+b) a + T.entry (n+a+b) b

private theorem boundary_succ (T : Triangle) (n a b : Nat) :
    boundary T n (a+1) (b+1) = boundary T n a (b+1) + boundary T n (a+1) b := by
  unfold boundary
  rw [show n+(a+1)+(b+1)=(n+a+b+1)+1 by omega, T.next (n+a+b+1) a, T.next (n+a+b+1) b,
    show n+a+(b+1)=n+a+b+1 by omega, show n+(a+1)+b=n+a+b+1 by omega]
  omega

private theorem central_succ (T : Triangle) (a b : Nat) :
    T.entry (a+1+(b+1)) (a+1) = T.entry (a+(b+1)) a + T.entry (a+1+b) (a+1) := by
  rw [show a+1+(b+1)=(a+b+1)+1 by omega, T.next,
    show a+(b+1)=a+b+1 by omega, show a+1+b=a+b+1 by omega]

/-- The bound is stated without natural subtraction so it can be applied
directly to a natural-number array satisfying the two boundary inequalities. -/
theorem comparison (T : Triangle) (F : Nat → Nat → Nat) (n D : Nat)
    (row : ∀ a, F a 0 ≤ T.entry (n+a) a * D)
    (col : ∀ b, F 0 b ≤ T.entry (n+b) b * D)
    (step : ∀ a b, F (a+1) (b+1) ≤ F a (b+1) + F (a+1) b) (a b : Nat) :
    F a b + T.entry (a+b) a * D ≤ (T.entry (n+a+b) a + T.entry (n+a+b) b) * D := by
  change F a b + T.entry (a+b) a * D ≤ boundary T n a b * D
  induction a generalizing b with
  | zero =>
    simp only [boundary, Nat.zero_add, Nat.add_zero, T.zero, Nat.add_mul, Nat.one_mul]
    have h := col b
    omega
  | succ a ih =>
    induction b with
    | zero =>
      simp only [boundary, Nat.add_zero, T.zero, T.diagonal, Nat.add_mul, Nat.one_mul]
      have h := row (a+1)
      omega
    | succ b inner =>
      rw [central_succ, boundary_succ, Nat.add_mul, Nat.add_mul]
      have left := ih (b+1)
      have pair := Nat.add_le_add left inner
      have split := step a b
      omega

/-- The greatest possible comparison coefficient allowed by these boundary data. -/
def envelope (T : Triangle) (n a b : Nat) : Nat :=
  T.entry (n+a+b) a + T.entry (n+a+b) b - T.entry (a+b) a

private theorem envelope_add (T : Triangle) (n a b : Nat) :
    envelope T n a b + T.entry (a+b) a = boundary T n a b := by
  apply Nat.sub_add_cancel
  have h := T.monotone a (a+b) (n+a+b) (by omega)
  omega

theorem axes (T : Triangle) (n a : Nat) :
    envelope T n a 0 = T.entry (n+a) a ∧ envelope T n 0 a = T.entry (n+a) a := by
  simp only [envelope, Nat.zero_add, Nat.add_zero, T.zero, T.diagonal]
  omega

theorem pascal (T : Triangle) (n a b : Nat) :
    envelope T n (a+1) (b+1) = envelope T n a (b+1) + envelope T n (a+1) b := by
  have whole := envelope_add T n (a+1) (b+1)
  rw [central_succ, boundary_succ] at whole
  have left := envelope_add T n a (b+1)
  have right := envelope_add T n (a+1) b
  omega

end Erdos77Pascal

#print axioms Erdos77Pascal.comparison
#print axioms Erdos77Pascal.axes
#print axioms Erdos77Pascal.pascal
