prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas
import Init.Data.Nat.Lemmas

namespace MathFleet.W104.GoldCharacter
open Lean.Grind
variable {F : Type} [Field F] [IsCharP F 2]

theorem frobenius_sum (x y : F) (s : Nat) :
    (x+y)^(2^s)=x^(2^s)+y^(2^s) := by
  induction s with
  | zero => simp only [Nat.pow_zero, Lean.Grind.Semiring.pow_one]
  | succ s ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    rw [Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add, ih]
    grind

theorem gold_derivative (s : Nat) (x : F) :
    x^(2^s+1)+(x+1)^(2^s+1)=x^(2^s)+x+1 := by
  rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ,
      frobenius_sum, Lean.Grind.Semiring.one_pow]
  grind

theorem fixed_translation (s : Nat) (x c : F) (hc : c^(2^s)=c) :
    (x+c)^(2^s)+(x+c)+1=x^(2^s)+x+1 := by
  rw [frobenius_sum, hc]
  grind

theorem gold_pencil (s : Nat) (x y u a eta : F)
    (ha : a^(2^s)=eta) (hx : x=u+a*y)
    (hy : (a+eta)*y=u^(2^s)+u+1+eta) :
    x^(2^s)+x+1=eta*(y^(2^s)+y+1) := by
  rw [hx, frobenius_sum, Lean.Grind.CommSemiring.mul_pow, ha]
  grind

theorem cubic_mixed_pair (s : Nat) (z w : F)
    (hf : w^(2^s)=w) (hw : w*w+w+1=0) :
    w*(z+(w+1))^(2^s+1)+(w+1)*(z+w)^(2^s+1)=z^(2^s+1)+1 := by
  have hfw : (w+1)^(2^s)=w+1 := by
    rw [frobenius_sum, hf, Lean.Grind.Semiring.one_pow]
  rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ,
      Lean.Grind.Semiring.pow_succ, frobenius_sum, hfw, frobenius_sum, hf]
  grind

#print axioms gold_derivative
#print axioms fixed_translation
#print axioms gold_pencil
#print axioms cubic_mixed_pair
end MathFleet.W104.GoldCharacter
