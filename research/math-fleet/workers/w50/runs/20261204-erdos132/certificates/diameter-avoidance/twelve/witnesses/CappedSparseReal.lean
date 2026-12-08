import CappedSparseCombination
import CappedSparseClosed
import SmallFieldPullback

namespace Erdos132.CappedSparseRows
open Erdos132.FourCoefficient

def realValue (t X Y : ℝ) (q : Quadratic) : ℝ :=
  eval q.c t + eval q.x t * X + eval q.y t * Y +
  eval q.xx t * X^2 + eval q.xy t * (X*Y) + eval q.yy t * Y^2

theorem value_add (t X Y : ℝ) (q r : Quadratic) :
    realValue t X Y (qzip add q r) = realValue t X Y q + realValue t X Y r := by
  simp only [realValue,qzip,eval_add]
  ring

theorem value_scale {m : Modulus} {t : ℝ} (root : equation m t = 0)
    (X Y : ℝ) (a : V) (q : Quadratic) (hq : ClosedQuadratic m q) :
    realValue t X Y (qmap (mul m a) q) = eval a t * realValue t X Y q := by
  simp only [realValue,qmap,eval_mul root a _ hq.constTerm,eval_mul root a _ hq.xTerm,
    eval_mul root a _ hq.yTerm,eval_mul root a _ hq.xxTerm,eval_mul root a _ hq.xyTerm,
    eval_mul root a _ hq.yyTerm]
  ring

/-- A verified sparse witness rules out any common physical solution of
the thirteen row equations for which the chosen target is nonzero. -/
theorem reject_witness (p : Certificate) (verified : verify p = true)
    (t X Y : ℝ) (root : equation (modulus p.chart) t = 0)
    (irreducible : Irreducible (modulusPoly (modulus p.chart)))
    (targetNZ : realValue t X Y (target p.chart p.goal) ≠ 0)
    (physical : ∀ i, i < 13 → realValue t X Y
      (row p.chart p.observer i (frame p.chart p.observer)) = 0) : False := by
  obtain ⟨_,reduced,nonzero,_,_⟩ := verify_spec p verified
  have denominator : eval p.denominator t ≠ 0 := by
    intro hz
    apply nonzero
    apply eval_injective root irreducible reduced (constant_closed _ 0)
    simpa [eval,constant] using hz
  have vanishes : realValue t X Y (scaledTarget p) = 0 := by
    apply target_of_rows p verified (fun q => realValue t X Y q = 0)
    · simp [realValue,zero,eval,constant]
    · intro a b ha hb
      rw [value_add,ha,hb,add_zero]
    · intro i hi coefficient
      have closed := row_closed p.chart p.observer i
      have vanished := physical i hi
      change realValue t X Y (qmap (mul (modulus p.chart) coefficient)
          (row p.chart p.observer i (frame p.chart p.observer))) = 0
      rw [value_scale root X Y coefficient _ closed,vanished,mul_zero]
  change realValue t X Y (qmap (mul (modulus p.chart) p.denominator)
      (target p.chart p.goal)) = 0 at vanishes
  rw [value_scale root X Y p.denominator _ (target_closed _ _)] at vanishes
  exact targetNZ ((mul_eq_zero.mp vanishes).resolve_left denominator)

end Erdos132.CappedSparseRows
#print axioms Erdos132.CappedSparseRows.reject_witness
