import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Ring.Pi

namespace OMA.S_mo_361229

/-- Ideals of finite index. -/
def FinIdeal (R : Type) [CommRing R] : Type := {I : Ideal R // Finite (R ⧸ I)}

/-- The profinite completion: compatible families in `∏_I R / I`. -/
def profCompl (R : Type) [CommRing R] : Subring (∀ I : FinIdeal R, R ⧸ I.1) where
  carrier := {f | ∀ (I J : FinIdeal R) (h : I.1 ≤ J.1), Ideal.Quotient.factor h (f I) = f J}
  mul_mem' {a b} ha hb I J h := by simp only [Pi.mul_apply, map_mul, ha I J h, hb I J h]
  one_mem' I J h := by simp
  add_mem' {a b} ha hb I J h := by simp only [Pi.add_apply, map_add, ha I J h, hb I J h]
  zero_mem' I J h := by simp
  neg_mem' {a} ha I J h := by simp only [Pi.neg_apply, map_neg, ha I J h]

end OMA.S_mo_361229
