prelude
import CappedScalarTargets
import CappedDenominatorNorm
import CappedSparseCombination

namespace Erdos132.CappedSparseRows.Scalar
open Erdos132.FourCoefficient
open Erdos132.FourCoefficient.Scalar (eval equation)
open Lean.Grind
attribute [local instance] Ring.intCast
variable {R : Type u} [Field R]
set_option Elab.async false

theorem denominator_nonzero [IsCharP R 0] (p : Certificate) (verified : verify p = true)
    (checked : DenominatorNorm.check p = true) (t : R) (root : equation (modulus p.chart) t = 0) :
    eval p.denominator t ≠ 0 := by
  have reduced := (verify_spec p verified).2.1
  obtain ⟨a,ha,identity⟩ := DenominatorNorm.check_spec p reduced checked
  have eqv := congrArg (fun v => eval v t) identity
  simp only [FourCoefficient.Scalar.eval_mul root _ _ reduced,
    FourCoefficient.Scalar.eval_constant] at eqv
  intro vanish
  rw [vanish,Semiring.mul_zero] at eqv
  have rem := (IsCharP.intCast_eq_zero_iff (α := R) 0 a).mp eqv.symm
  change a % (0 : Int) = 0 at rem
  rw [Int.emod_zero] at rem
  exact ha rem

theorem reject_witness [IsCharP R 0] (p : Certificate) (verified : verify p = true)
    (checked : DenominatorNorm.check p = true) (t X Y : R)
    (root : equation (modulus p.chart) t = 0)
    (x0 : X ≠ 0) (y0 : Y ≠ 0) (x1 : X ≠ 1) (y1 : Y ≠ 1)
    (physical : ∀ i, i < 13 → value t X Y
      (row p.chart p.observer i (frame p.chart p.observer)) = 0) : False := by
  have vanishes : value t X Y (scaledTarget p) = 0 := by
    apply target_of_rows p verified (fun q => value t X Y q = 0)
    · simp only [value,zero,FourCoefficient.Scalar.eval_constant,Ring.intCast_zero]
      grind only
    · intro a b ha hb
      rw [value_add,ha,hb,Semiring.add_zero]
    · intro i hi coefficient
      change value t X Y (qmap (mul (modulus p.chart) coefficient)
          (row p.chart p.observer i (frame p.chart p.observer))) = 0
      rw [value_scale root X Y coefficient _ (row_closed ..),physical i hi,Semiring.mul_zero]
  change value t X Y (qmap (mul (modulus p.chart) p.denominator) (target p.chart p.goal)) = 0 at vanishes
  rw [value_scale root X Y p.denominator _ (target_closed ..)] at vanishes
  exact target_nonzero p.chart p.goal t X Y root x0 y0 x1 y1
    ((Field.of_mul_eq_zero vanishes).resolve_left (denominator_nonzero p verified checked t root))

end Erdos132.CappedSparseRows.Scalar
#print axioms Erdos132.CappedSparseRows.Scalar.denominator_nonzero
#print axioms Erdos132.CappedSparseRows.Scalar.reject_witness
