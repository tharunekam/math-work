import Mathlib

/-!
# Modulo-five obstruction to the 14 + 21 distance-component quotient

The competing quotient gives a symmetric zero-diagonal matrix X on 21
indices, with row sums eight and (X + 4 I)(X − I) = 4 J. We prove the
resulting matrix identities impossible without spectral multiplicity
arguments. Session sess-20261210-0059-a615.
-/
namespace Cage70.ComponentObstruction
open Matrix

abbrev M := Matrix (Fin 21) (Fin 21) (ZMod 5)

theorem trace_obstruction (X J : M)
    (traceX : X.trace = 0) (traceJ : J.trace = 21)
    (left : X * J = 8 • J) (right : J * X = 8 • J)
    (square : J * J = 21 • J)
    (poly : (X + 4) * (X - 1) = 4 • J) : False := by
  let Y := X - 1 - 2 • J
  have five : (5 : M) = 0 := by
    ext i j
    change Matrix.diagonal (fun _ : Fin 21 => (5 : ZMod 5)) i j = _
    norm_num [Matrix.diagonal_apply]
  have add : X + 4 = X - 1 := by
    have s : (4 : M) + 1 = 0 := by norm_num [← five]
    exact eq_sub_iff_add_eq.mpr (by rw [add_assoc, s, add_zero])
  rw [add] at poly
  have cancel : 5 • J = 0 := by
    ext i j
    simp [Matrix.smul_apply, nsmul_eq_mul]
  have sy : Y ^ 2 = 0 := by
    dsimp [Y]
    rw [pow_two, sub_mul, mul_sub, poly, mul_sub]
    simp only [mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub, left, right,
      square, one_mul, mul_one, smul_sub, smul_smul]
    calc
      _ = -(4 • (5 • J)) := by abel
      _ = 0 := by rw [cancel, smul_zero, neg_zero]
  have fifth : Y ^ 5 = 0 := by
    rw [show (5 : ℕ) = 2 + 3 by decide, pow_add, sy, zero_mul]
  have tr := ZMod.trace_pow_card Y
  rw [fifth, Matrix.trace_zero] at tr
  have val : Y.trace = (2 : ZMod 5) := by
    dsimp [Y]
    rw [Matrix.trace_sub, Matrix.trace_sub, traceX, Matrix.trace_one, Matrix.trace_smul, traceJ]
    norm_num [nsmul_eq_mul]
  rw [val] at tr
  exact (by decide : (0 : ZMod 5) ≠ 2) tr

end Cage70.ComponentObstruction
#print axioms Cage70.ComponentObstruction.trace_obstruction
