module
prelude
public import CappedScalarTargets
public import CappedPhysicalClosure
public import ObserverGramRows

@[expose] public section
namespace Erdos132.CappedSparseRows.Scalar
open Erdos132.FourCoefficient
open Erdos132.FourCoefficient.Scalar (eval equation)
open Lean.Grind
attribute [local instance] Ring.intCast
variable {R : Type u} [Field R]
set_option Elab.async false

theorem linear_con (t X Y : R) (u : V) : linearValue t X Y (con u) = eval u t := by
  simp only [linearValue,con,FourCoefficient.Scalar.eval_constant,Ring.intCast_zero]
  grind only

theorem linear_add (t X Y : R) (u v : Linear) :
    linearValue t X Y (lzip add u v) = linearValue t X Y u + linearValue t X Y v := by
  simp only [linearValue,lzip,FourCoefficient.Scalar.eval_add]
  grind only

theorem linear_sub (t X Y : R) (u v : Linear) :
    linearValue t X Y (lzip sub u v) = linearValue t X Y u - linearValue t X Y v := by
  simp only [linearValue,lzip,FourCoefficient.Scalar.eval_sub]
  grind only

theorem linear_scale {m : Modulus} {t : R} (root : equation m t=0)
    (X Y : R) (u : V) (v : Linear) (h : ClosedLinear m v) :
    linearValue t X Y (lmap (mul m u) v) = eval u t*linearValue t X Y v := by
  simp only [linearValue,lmap,FourCoefficient.Scalar.eval_mul root _ _ h.constTerm,
    FourCoefficient.Scalar.eval_mul root _ _ h.xTerm,FourCoefficient.Scalar.eval_mul root _ _ h.yTerm]
  grind only

theorem value_sub (t X Y : R) (a b : Quadratic) :
    value t X Y (qzip sub a b) = value t X Y a-value t X Y b := by
  simp only [value,qzip,FourCoefficient.Scalar.eval_sub]
  grind only

attribute [local simp] linear_con linear_add linear_sub linear_scale value_add value_sub value_prod value_scale
  FourCoefficient.Scalar.eval_add FourCoefficient.Scalar.eval_sub FourCoefficient.Scalar.eval_scale
  FourCoefficient.Scalar.eval_mul FourCoefficient.Scalar.eval_constant

local macro "close_chart_term" : tactic =>
  `(tactic| solve_by_elim (maxDepth := 16) only [*, PhysicalClosure.edge_closed,
    PhysicalClosure.star_closed,PhysicalClosure.con_closed,constant_closed,PhysicalClosure.prod_closed,
    PhysicalClosure.linear_add_closed,PhysicalClosure.linear_sub_closed,add_closed,sub_closed,
    mul_closed,scale_closed,PhysicalClosure.x_closed,PhysicalClosure.y_closed])

theorem affine_value (c : Shape) (w i : Nat) (t X Y : R) (root : equation (modulus c) t=0) :
    linearValue t X Y (line c w i (frame c w)) = ObserverGramRows.affineRow
      (eval (edge c 0 1) t) (eval (edge c 0 2) t) (eval (edge c 1 2) t)
      (eval (edge c 0 i) t) (eval (edge c 1 i) t) (eval (edge c 2 i) t)
      (linearValue t X Y (star c w 0)) (linearValue t X Y (star c w 1))
      (linearValue t X Y (star c w 2)) (linearValue t X Y (star c w i)) := by
  have two : ((2 : Int) : R) = 2 := by grind
  have four : ((4 : Int) : R) = 4 := by grind
  simp (disch := close_chart_term) [line,frame,ObserverGramRows.affineRow,two,four]
  grind only

theorem norm_value (c : Shape) (w : Nat) (t X Y : R) (root : equation (modulus c) t=0) :
    value t X Y (norm c w (frame c w)) = ObserverGramRows.normRow
      (eval (edge c 0 1) t) (eval (edge c 0 2) t) (eval (edge c 1 2) t)
      (linearValue t X Y (star c w 0)) (linearValue t X Y (star c w 1))
      (linearValue t X Y (star c w 2)) := by
  have four : ((4 : Int) : R) = 4 := by grind
  simp (disch := close_chart_term) [norm,frame,ObserverGramRows.normRow,four,Ring.intCast_one]
  grind only

end Erdos132.CappedSparseRows.Scalar
#print axioms Erdos132.CappedSparseRows.Scalar.affine_value
#print axioms Erdos132.CappedSparseRows.Scalar.norm_value
