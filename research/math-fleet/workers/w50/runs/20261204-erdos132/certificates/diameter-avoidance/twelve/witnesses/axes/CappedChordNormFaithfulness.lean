prelude
import CappedFieldEvaluation
import CappedChordNormArchive

namespace Erdos132.CappedChordNorm
open Erdos132.FourCoefficient
open Erdos132.FourCoefficient.Scalar (eval equation)
open Erdos132.CappedSparseRows
open Lean.Grind
attribute [local instance] Ring.intCast
variable {R : Type u} [Field R] [IsCharP R 0]

/-- Every root of the chart equation detects all zero chord determinants.
The finite cofactor norm excludes false zeros in every characteristic-zero embedding. -/
theorem parallel_iff_root (c : Shape) (i j k l : Fin 7) (t : R)
    (root : equation (modulus c) t = 0) :
    CappedAxisMasks.parallel c i.val j.val k.val l.val ↔ eval (gap c i.val j.val k.val l.val) t = 0 := by
  rw [parallel_iff_gap]
  let v := gap c i.val j.val k.val l.val
  constructor
  · intro h
    rw [h,FourCoefficient.Scalar.eval_constant,Ring.intCast_zero]
  · intro vanish
    by_cases hz : v = constant 0
    · exact hz
    · have ne := nonzero_norm c i.val j.val k.val l.val (all_norms c i j k l) hz
      have closed : Closed (modulus c) v := gap_closed ..
      have id := DenominatorNorm.cofactor_identity c v closed
      have valued := congrArg (fun w => eval w t) id
      change eval v t = 0 at vanish
      simp only [FourCoefficient.Scalar.eval_mul root _ _ closed,
        FourCoefficient.Scalar.eval_constant,vanish,Semiring.mul_zero] at valued
      have rem := (IsCharP.intCast_eq_zero_iff (α := R) 0 (DenominatorNorm.integerNorm c v)).mp valued.symm
      change DenominatorNorm.integerNorm c v % (0 : Int) = 0 at rem
      rw [Int.emod_zero] at rem
      exact (ne rem).elim

theorem parallel_iff_evaluated (c : Shape) (i j k l : Fin 7) (t : R)
    (root : equation (modulus c) t = 0) :
    CappedAxisMasks.parallel c i.val j.val k.val l.val ↔
      (eval (edge c i.val l.val) t+eval (edge c j.val k.val) t-
        (eval (edge c i.val k.val) t+eval (edge c j.val l.val) t))^2 =
        4*eval (edge c i.val j.val) t*eval (edge c k.val l.val) t := by
  rw [parallel_iff_root c i j k l t root]
  have four : ((4 : Int) : R) = 4 := by grind
  rw [gap,FourCoefficient.Scalar.eval_sub,
    FourCoefficient.Scalar.eval_mul root _ _ (mixed_closed c i.val j.val k.val l.val),
    FourCoefficient.Scalar.eval_scale,
    FourCoefficient.Scalar.eval_mul root _ _ (edge_closed c k.val l.val),four]
  simp only [mixedVector,FourCoefficient.Scalar.eval_sub,FourCoefficient.Scalar.eval_add]
  grind only

end Erdos132.CappedChordNorm
#print axioms Erdos132.CappedChordNorm.parallel_iff_root
#print axioms Erdos132.CappedChordNorm.parallel_iff_evaluated
