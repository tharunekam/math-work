import RamseyMesoscopic

namespace Erdos77Mesoscopic

open SimpleGraph

/-- The two boundary binomials solve the interior Pascal recurrence. -/
private def boundaryWeight (n a b : ℕ) : ℕ :=
  (n+a+b).choose a + (n+a+b).choose b

private theorem boundary_succ (n a b : ℕ) :
    boundaryWeight n (a+1) (b+1) = boundaryWeight n a (b+1) + boundaryWeight n (a+1) b := by
  unfold boundaryWeight
  rw [show n+(a+1)+(b+1)=(n+a+b+1)+1 by omega, Nat.choose_succ_succ, Nat.choose_succ_succ,
    show n+a+(b+1)=n+a+b+1 by omega, show n+(a+1)+b=n+a+b+1 by omega]
  omega

private theorem central_succ (a b : ℕ) :
    (a+1+(b+1)).choose (a+1) = (a+(b+1)).choose a + (a+1+b).choose (a+1) := by
  rw [show a+1+(b+1)=(a+b+1)+1 by omega, Nat.choose_succ_succ,
    show a+(b+1)=a+b+1 by omega, show a+1+b=a+b+1 by omega]

/-- Subtracting the central binomial removes the duplicate unit of
boundary mass on each coordinate axis. The resulting coefficient is the
exact Pascal extension of the two strip boundaries. -/
theorem sharp_pascal_envelope (F : ℕ → ℕ → ℕ) (n D : ℕ)
    (row : ∀ a, F a 0 ≤ (n+a).choose a * D) (col : ∀ b, F 0 b ≤ (n+b).choose b * D)
    (step : ∀ a b, F (a+1) (b+1) ≤ F a (b+1) + F (a+1) b) (a b : ℕ) :
    F a b + (a+b).choose a * D ≤ ((n+a+b).choose a + (n+a+b).choose b) * D := by
  change F a b + (a+b).choose a * D ≤ boundaryWeight n a b * D
  induction a generalizing b with
  | zero =>
    simpa [boundaryWeight, Nat.add_mul, Nat.add_comm] using Nat.add_le_add_right (col b) D
  | succ a ih =>
    induction b with
    | zero =>
      simpa [boundaryWeight, Nat.add_mul] using Nat.add_le_add_right (row (a+1)) D
    | succ b inner =>
      rw [central_succ, boundary_succ, Nat.add_mul, Nat.add_mul]
      have left := ih (b+1)
      have pair := Nat.add_le_add left inner
      have split := step a b
      omega

/-- This coefficient realizes equality in the abstract recurrence and
in both boundary conditions. Any stricter pointwise improvement must
use further information about the actual Ramsey array. -/
def envelope (n a b : ℕ) : ℕ :=
  (n+a+b).choose a + (n+a+b).choose b - (a+b).choose a

private theorem envelope_add (n a b : ℕ) :
    envelope n a b + (a+b).choose a = boundaryWeight n a b := by
  apply Nat.sub_add_cancel
  exact (Nat.choose_le_choose a (by omega : a+b ≤ n+a+b)).trans (Nat.le_add_right _ _)

theorem envelope_axes (n a : ℕ) :
    envelope n a 0 = (n+a).choose a ∧ envelope n 0 a = (n+a).choose a := by
  constructor <;> simp [envelope, Nat.add_comm]

theorem envelope_pascal (n a b : ℕ) :
    envelope n (a+1) (b+1) = envelope n a (b+1) + envelope n (a+1) b := by
  have whole := envelope_add n (a+1) (b+1)
  rw [central_succ, boundary_succ] at whole
  have left := envelope_add n a (b+1)
  have right := envelope_add n (a+1) b
  omega

/-- A bivariate bound for the true Ramsey numbers, relative to a single
diagonal value. Off-diagonal entries on either boundary receive their
own strip coefficient. -/
theorem ramsey_pascal_envelope (n a b : ℕ) :
    classicalRamsey (n+1+a) (n+1+b) + (a+b).choose a * diagonalRamsey (n+1) ≤
      ((n+a+b).choose a + (n+a+b).choose b) * diagonalRamsey (n+1) := by
  apply sharp_pascal_envelope (fun x y => classicalRamsey (n+1+x) (n+1+y)) n (diagonalRamsey (n+1))
  · intro x
    rw [Nat.add_zero, ramsey_transpose, ← Nat.choose_symm_add]
    exact mixed_strip n x
  · intro y
    rw [Nat.add_zero, ← Nat.choose_symm_add]
    exact mixed_strip n y
  · intro x y
    exact pascal (by omega) (by omega)

/-- On the diagonal the exact coefficient becomes twice one binomial
minus the central overlap. -/
theorem diagonal_sharp_envelope (n d : ℕ) :
    diagonalRamsey (n+1+d) ≤
      (2*(n+d+d).choose d - (d+d).choose d) * diagonalRamsey (n+1) := by
  have h := ramsey_pascal_envelope n d d
  change diagonalRamsey (n+1+d) + (d+d).choose d * diagonalRamsey (n+1) ≤ _ at h
  rw [Nat.sub_mul, Nat.mul_assoc]
  rw [Nat.add_mul] at h
  omega

end Erdos77Mesoscopic

#print axioms Erdos77Mesoscopic.sharp_pascal_envelope
#print axioms Erdos77Mesoscopic.ramsey_pascal_envelope
#print axioms Erdos77Mesoscopic.diagonal_sharp_envelope
#print axioms Erdos77Mesoscopic.envelope_axes
#print axioms Erdos77Mesoscopic.envelope_pascal
