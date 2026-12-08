module
prelude
public import CappedFieldEvaluation
public import CappedSparseClosed
@[expose] public section
namespace Erdos132.CappedSparseRows.Scalar
open Erdos132.FourCoefficient
open Erdos132.FourCoefficient.Scalar (eval equation)
open Lean.Grind
attribute [local instance] Ring.intCast
variable {R : Type u} [Field R]
set_option Elab.async false

def value (t X Y : R) (q : Quadratic) : R :=
  eval q.c t + eval q.x t*X + eval q.y t*Y +
  eval q.xx t*X^2 + eval q.xy t*(X*Y) + eval q.yy t*Y^2

theorem value_add (t X Y : R) (q r : Quadratic) :
    value t X Y (qzip add q r) = value t X Y q + value t X Y r := by
  simp only [value,qzip,FourCoefficient.Scalar.eval_add]
  grind only

theorem value_scale {m : Modulus} {t : R} (root : equation m t = 0)
    (X Y : R) (a : V) (q : Quadratic) (h : ClosedQuadratic m q) :
    value t X Y (qmap (mul m a) q) = eval a t * value t X Y q := by
  simp only [value,qmap,FourCoefficient.Scalar.eval_mul root a _ h.constTerm,
    FourCoefficient.Scalar.eval_mul root a _ h.xTerm,FourCoefficient.Scalar.eval_mul root a _ h.yTerm,
    FourCoefficient.Scalar.eval_mul root a _ h.xxTerm,FourCoefficient.Scalar.eval_mul root a _ h.xyTerm,
    FourCoefficient.Scalar.eval_mul root a _ h.yyTerm]
  grind only


end Erdos132.CappedSparseRows.Scalar
#print axioms Erdos132.CappedSparseRows.Scalar.value_scale
