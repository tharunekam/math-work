import ReflectedSparseSoundness
import ScaledTrilateration

namespace Erdos132.TrilaterationPolynomial

open Erdos132.ReflectedSparse

def area (a b c : Poly) : Poly :=
  sub (mul (constant 4) (mul a b)) (mul (sub (add a b) c) (sub (add a b) c))

def norm (a b c u v : Poly) : Poly :=
  add (sub (mul b (mul (add a u) (add a u)))
    (mul (sub (add a b) c) (mul (add a u) (add b v))))
    (mul a (mul (add b v) (add b v)))

def spoke (a b c u v ra rb rc : Poly) : Poly :=
  sub (sub (add (norm a b c u v) (mul (area a b c) ra))
    (mul (sub (mul (constant 2) (mul b (add a u))) (mul (sub (add a b) c) (add b v)))
      (sub (add a ra) rb)))
    (mul (sub (mul (constant 2) (mul a (add b v))) (mul (sub (add a b) c) (add a u)))
      (sub (add b ra) rc))

theorem eval_area (X : Nat → ℝ) (a b c : Poly) :
    eval X (area a b c) =
      Erdos132.ScaledTrilateration.areaFactor (eval X a) (eval X b) (eval X c) := by
  simp only [area, Erdos132.ScaledTrilateration.areaFactor,
    eval_sub, eval_mul, eval_add, eval_constant] <;> ring

theorem eval_norm (X : Nat → ℝ) (a b c u v : Poly) :
    eval X (norm a b c u v) =
      Erdos132.ScaledTrilateration.normNumerator
        (eval X a) (eval X b) (eval X c) (eval X u) (eval X v) := by
  simp only [norm, Erdos132.ScaledTrilateration.normNumerator,
    eval_sub, eval_mul, eval_add, eval_constant] <;> ring

theorem eval_spoke (X : Nat → ℝ) (a b c u v ra rb rc : Poly) :
    eval X (spoke a b c u v ra rb rc) =
      Erdos132.ScaledTrilateration.spokeNumerator
        (eval X a) (eval X b) (eval X c) (eval X u) (eval X v)
        (eval X ra) (eval X rb) (eval X rc) := by
  simp only [spoke, eval_sub, eval_mul, eval_add, eval_constant, eval_area, eval_norm,
    Erdos132.ScaledTrilateration.spokeNumerator] <;> ring

structure NonzeroCertificate where
  subject : Poly
  modulus : Poly
  multiplier : Poly
  correction : Poly
  scale : Int

def NonzeroCertificate.checked (certificate : NonzeroCertificate) : Bool :=
  decide (certificate.scale ≠ 0) &&
    isZero (sub
      (sub (mul certificate.multiplier certificate.subject)
        (mul certificate.correction certificate.modulus))
      (constant certificate.scale))

/-- The integer identity excludes a zero subject at every real root of the modulus. -/
theorem NonzeroCertificate.nonzero (certificate : NonzeroCertificate)
    (checked : certificate.checked = true) (X : Nat → ℝ)
    (root : eval X certificate.modulus = 0) : eval X certificate.subject ≠ 0 := by
  obtain ⟨nonzero, identity⟩ := Bool.and_eq_true_iff.mp checked
  have nonzeroInteger : certificate.scale ≠ 0 := of_decide_eq_true nonzero
  have nonzeroReal : (certificate.scale : ℝ) ≠ 0 := by exact_mod_cast nonzeroInteger
  have equality := equal_of_checked X identity
  rw [eval_sub, eval_mul, eval_mul, eval_constant, root, mul_zero, sub_zero] at equality
  intro zero
  rw [zero, mul_zero] at equality
  exact nonzeroReal equality.symm

end Erdos132.TrilaterationPolynomial

#print axioms Erdos132.TrilaterationPolynomial.eval_area
#print axioms Erdos132.TrilaterationPolynomial.eval_norm
#print axioms Erdos132.TrilaterationPolynomial.eval_spoke
#print axioms Erdos132.TrilaterationPolynomial.NonzeroCertificate.nonzero
