import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

namespace W9061591.MaxwellSectors
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Maxwell
open scoped InnerProductSpace

theorem frame_inner_invariant {g : GaugeGroup} (B : Coordinates g) (u : g.image)
    (x y x' y' : Color B.m)
    (hx : B.matrix x' = u.val.val * B.matrix x * star u.val.val)
    (hy : B.matrix y' = u.val.val * B.matrix y * star u.val.val) :
    inner ℝ x' y' = inner ℝ x y := by
  let U := u.val.val
  let X := B.matrix x
  let Y := B.matrix y
  have unit : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp u.val.property
  have prod : (U*X*star U)*(U*Y*star U) = U*(X*Y)*star U := by
    calc
      (U*X*star U)*(U*Y*star U) = U*X*(star U*U)*Y*star U := by simp only [mul_assoc]
      _ = U*(X*Y)*star U := by rw [unit,mul_one,mul_assoc U X Y]
  have tr : (U*(X*Y)*star U).trace = (X*Y).trace := by
    rw [Matrix.trace_mul_comm (U*(X*Y)) (star U),← mul_assoc,unit,one_mul]
  have first := B.traceForm x' y'
  have second := B.traceForm x y
  rw [hx,hy] at first
  change -((U*X*star U)*(U*Y*star U)).trace.re = _ at first
  rw [prod,tr] at first
  exact mul_left_cancel₀ (by positivity : ((g.n+1 : ℕ) : ℝ) ≠ 0) (first.symm.trans second)

theorem jet_pair_invariant {g : GaugeGroup} (B : Coordinates g) (u : g.image)
    {j k : ℕ} (A : B.shell j) (D : B.shell k) (a b c d : Axis)
    (v : Fin j → Spacetime) (w : Fin k → Spacetime) :
    inner ℝ ((B.rotate u j A).val a b v) ((B.rotate u k D).val c d w) =
    inner ℝ (A.val a b v) (D.val c d w) :=
  frame_inner_invariant B u _ _ _ _ (B.adjoint u j A a b v) (B.adjoint u k D c d w)

end W9061591.MaxwellSectors
