module
prelude
public import CappedScalarQuadratic

@[expose] public section
namespace Erdos132.CappedSparseRows.Scalar
open Erdos132.FourCoefficient
open Erdos132.FourCoefficient.Scalar (eval equation)
open Lean.Grind
attribute [local instance] Ring.intCast
variable {R : Type u} [Field R]
set_option Elab.async false

def linearValue (t X Y : R) (v : Linear) : R :=
  eval v.c t + eval v.x t*X + eval v.y t*Y

theorem value_prod {m : Modulus} {t : R} (root : equation m t = 0)
    (X Y : R) (a b : Linear) (h : ClosedLinear m b) :
    value t X Y (prod m a b) = linearValue t X Y a * linearValue t X Y b := by
  simp only [value,prod,linearValue,FourCoefficient.Scalar.eval_add,
    FourCoefficient.Scalar.eval_mul root _ _ h.constTerm,
    FourCoefficient.Scalar.eval_mul root _ _ h.xTerm,
    FourCoefficient.Scalar.eval_mul root _ _ h.yTerm]
  grind only

private theorem constant_form (m : Modulus) (x : Int) :
    ClosedLinear m (con (constant x)) := ⟨constant_closed ..,constant_closed ..,constant_closed ..⟩

private theorem y_form (m : Modulus) : ClosedLinear m (lzip sub linY (con (constant 1))) :=
  ⟨sub_closed (constant_closed ..) (constant_closed ..),
   sub_closed (constant_closed ..) (constant_closed ..),
   sub_closed (constant_closed ..) (constant_closed ..)⟩

theorem target_nonzero (c : Shape) (n : Nat) (t X Y : R) (root : equation (modulus c) t = 0)
    (x0 : X ≠ 0) (y0 : Y ≠ 0) (x1 : X ≠ 1) (y1 : Y ≠ 1) :
    value t X Y (target c n) ≠ 0 := by
  have one : linearValue t X Y (con (constant 1)) = 1 := by
    simp only [linearValue,con,FourCoefficient.Scalar.eval_constant,Ring.intCast_zero,Ring.intCast_one]
    grind only
  have vx : linearValue t X Y linX = X := by
    simp only [linearValue,linX,FourCoefficient.Scalar.eval_constant,Ring.intCast_zero,Ring.intCast_one]
    grind only
  have vy : linearValue t X Y linY = Y := by
    simp only [linearValue,linY,FourCoefficient.Scalar.eval_constant,Ring.intCast_zero,Ring.intCast_one]
    grind only
  have minus (a b : Linear) : linearValue t X Y (lzip sub a b) =
      linearValue t X Y a - linearValue t X Y b := by
    simp only [linearValue,lzip,FourCoefficient.Scalar.eval_sub]
    grind only
  match n with
  | 0 => rw [target,value_prod root _ _ _ _ (constant_form ..),one]; grind only
  | 1 => rw [target,value_prod root _ _ _ _ (constant_form ..),one,vx]; grind only
  | 2 => rw [target,value_prod root _ _ _ _ (constant_form ..),one,vy]; grind only
  | _+3 =>
    change value t X Y (prod (modulus c)
      (lzip sub linX (con (constant 1))) (lzip sub linY (con (constant 1)))) ≠ 0
    rw [value_prod root _ _ _ _ (y_form ..),minus,minus,one,vx,vy]
    intro h
    rcases Field.of_mul_eq_zero h with h | h <;> grind only

end Erdos132.CappedSparseRows.Scalar
#print axioms Erdos132.CappedSparseRows.Scalar.value_prod
#print axioms Erdos132.CappedSparseRows.Scalar.target_nonzero
