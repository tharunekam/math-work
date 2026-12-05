module
prelude
public import BoseQuarticReduction
public import BosePolynomialEvaluation

@[expose] public section
namespace Erdos41.BoseDegreeThree
open Lean.Grind
open BoseFourPointIdentity BosePolynomialEvaluation
attribute [local instance] Ring.intCast Semiring.natCast
universe u
variable {K : Type u} [Field K]

theorem Base.value (B : Base K) {s : K} (hs : B.Mem s) (p : Poly) :
    B.Mem (atPoint s p) := by
  induction p with
  | nil => exact B.zero
  | cons c p ih => exact B.add (B.integer c) (B.mul hs ih)

private theorem coefficients (s : K) :
    atPoint s D=den s ∧ atPoint s c0=s^3 ∧
    atPoint s c1=s^2+s^3 ∧ atPoint s c2=s+s^2+s^3 := by
  simp only [D,c0,c1,c2,den,atPoint,Ring.intCast_zero,Ring.intCast_one]
  grind

theorem cubic_scaled (s t a b c : K)
    (ea : den s*a=s+s^2+s^3) (eb : den s*b=s^2+s^3) (ec : den s*c=s^3)
    (cubic : t^3+a*t^2+b*t+c=0) :
    den s*t^3+(s+s^2+s^3)*t^2+(s^2+s^3)*t+s^3=0 := by
  rw [←ea,←eb,←ec]
  calc den s*t^3+den s*a*t^2+den s*b*t+den s*c =
      den s*(t^3+a*t^2+b*t+c) := by grind
       _ = 0 := by rw [cubic,Semiring.mul_zero]

private theorem next_scaled (s t a b c e : K)
    (cubic : den s*t^3+(s+s^2+s^3)*t^2+(s^2+s^3)*t+s^3=0)
    (old : a+b*t+c*t^2=e) :
    -(s^3*c)+(den s*a-(s^2+s^3)*c)*t+
      (den s*b-(s+s^2+s^3)*c)*t^2 = den s*t*e := by
  calc -(s^3*c)+(den s*a-(s^2+s^3)*c)*t+(den s*b-(s+s^2+s^3)*c)*t^2 =
      den s*t*(a+b*t+c*t^2)-c*(den s*t^3+(s+s^2+s^3)*t^2+(s^2+s^3)*t+s^3) := by grind
       _ = den s*t*e := by rw [old,cubic,Semiring.mul_zero]; grind

theorem power_value (s t : K)
    (cubic : den s*t^3+(s+s^2+s^3)*t^2+(s^2+s^3)*t+s^3=0) (n : Nat) :
    atPoint s (powers n).a+atPoint s (powers n).b*t+atPoint s (powers n).c*t^2 =
      (den s)^n*t^n := by
  induction n with
  | zero =>
    simp [powers,atPoint,Ring.intCast_one,Semiring.mul_zero,Semiring.zero_mul,
      Semiring.add_zero,Semiring.pow_zero,Semiring.one_mul]
  | succ n ih =>
    obtain ⟨hD,h0,h1,h2⟩ := coefficients s
    change atPoint s (neg (mul c0 (powers n).c))+
      atPoint s (sub (mul D (powers n).a) (mul c1 (powers n).c))*t+
      atPoint s (sub (mul D (powers n).b) (mul c2 (powers n).c))*t^2=_
    simp only [at_neg,at_sub,at_mul,hD,h0,h1,h2]
    rw [next_scaled s t _ _ _ _ cubic ih,Semiring.pow_succ,Semiring.pow_succ]
    grind

theorem power_denominator (s : K) (n : Nat) :
    atPoint s (powers n).denominator = (den s)^n := by
  induction n with
  | zero => simp [powers,atPoint,Ring.intCast_one,Semiring.mul_zero,Semiring.add_zero,Semiring.pow_zero]
  | succ n ih =>
    change atPoint s (mul D (powers n).denominator)=_
    rw [at_mul,(coefficients s).1,ih,Semiring.pow_succ,CommSemiring.mul_comm]

def rowValue (s t : K) (r : Numerator) : K :=
  atPoint s r.a+atPoint s r.b*t+atPoint s r.c*t^2

theorem remainder_value (s t : K)
    (cubic : den s*t^3+(s+s^2+s^3)*t^2+(s^2+s^3)*t+s^3=0) (n : Nat) :
    rowValue s t (remainders n)=(den s)^n*(t^n-1) := by
  change atPoint s (sub (powers n).a (powers n).denominator)+
    atPoint s (powers n).b*t+atPoint s (powers n).c*t^2=_
  rw [at_sub,power_denominator]
  have h := power_value s t cubic n
  grind

end Erdos41.BoseDegreeThree
#print axioms Erdos41.BoseDegreeThree.remainder_value
#print axioms Erdos41.BoseDegreeThree.Base.value
