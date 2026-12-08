import CappedSparseCombination
import SmallFieldPullback

namespace Erdos132.CappedSparseRows
open Erdos132.FourCoefficient

/-- All six coefficients of a physical squared-distance row lie in the
reduced basis for the selected field. The multiplier may be any integer
coefficient vector. -/
structure ClosedQuadratic (m : Modulus) (q : Quadratic) : Prop where
  constTerm : Closed m q.c
  xTerm : Closed m q.x
  yTerm : Closed m q.y
  xxTerm : Closed m q.xx
  xyTerm : Closed m q.xy
  yyTerm : Closed m q.yy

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
    (closedTarget : ClosedQuadratic (modulus p.chart) (target p.chart p.goal))
    (targetNZ : realValue t X Y (target p.chart p.goal) ≠ 0)
    (physical : ∀ i, i < 13 →
      let q := row p.chart p.observer i (frame p.chart p.observer)
      ClosedQuadratic (modulus p.chart) q ∧ realValue t X Y q = 0) : False := by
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
      obtain ⟨closed,vanished⟩ := physical i hi
      change realValue t X Y (qmap (mul (modulus p.chart) coefficient)
          (row p.chart p.observer i (frame p.chart p.observer))) = 0
      rw [value_scale root X Y coefficient _ closed,vanished,mul_zero]
  change realValue t X Y (qmap (mul (modulus p.chart) p.denominator)
      (target p.chart p.goal)) = 0 at vanishes
  rw [value_scale root X Y p.denominator _ closedTarget] at vanishes
  exact targetNZ ((mul_eq_zero.mp vanishes).resolve_left denominator)

end Erdos132.CappedSparseRows
#print axioms Erdos132.CappedSparseRows.reject_witness
