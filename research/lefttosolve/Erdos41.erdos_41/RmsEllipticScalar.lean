module
prelude
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Power2

@[expose] public section
namespace Erdos41.RmsEllipticScalar

/-- Nonnegative rational expressions. Subtraction is truncated; the
positivity checks on the finite expression certify each positive difference. -/
structure Fraction where
  num : Nat
  den : Nat
deriving Repr

def whole (n : Nat) : Fraction := ⟨n,1⟩
def add (a b : Fraction) : Fraction := ⟨a.num*b.den+b.num*a.den,a.den*b.den⟩
def sub (a b : Fraction) : Fraction := ⟨a.num*b.den-b.num*a.den,a.den*b.den⟩
def mul (a b : Fraction) : Fraction := ⟨a.num*b.num,a.den*b.den⟩
def div (a b : Fraction) : Fraction := ⟨a.num*b.den,a.den*b.num⟩
def pow (a : Fraction) (n : Nat) : Fraction := ⟨a.num^n,a.den^n⟩

/-- The two coordinates are the partial sum and its last term. -/
def moment : Nat → Fraction × Fraction
  | 0 => (whole 1,whole 1)
  | i+1 =>
    let prev := moment i
    let next := mul prev.2 ⟨(2*i+1)^2,(4*i+3)*(4*i+5)⟩
    (add prev.1 next,next)

def lower (A J k D order : Nat) : Fraction :=
  let one := whole 1
  let r : Fraction := ⟨A-1,A⟩
  let angular := sub (moment order).1 ⟨2,2^(2*k)⟩
  let theta := div (mul (pow r 2) angular) (sub one (pow r 2))
  let signalSq := mul (mul (whole (2*(D-1)^2*(J-k*A-A)^2)) (pow r 12))
    (pow (sub (mul (whole 2) theta) one) 2)
  let numerator := mul (pow (sub one (pow r 4)) 4) signalSq
  let denominator := mul (mul (whole (D^2)) (add (mul (whole (8*J)) (sub one (pow r 4))) (whole 16)))
    (add (mul (whole J) (sub one (pow r 12))) (whole 2))
  div numerator denominator

def beats (r : Fraction) (p q : Nat) : Prop := p*r.den<q*r.num ∧ 0<r.den

instance (r : Fraction) (p q : Nat) : Decidable (beats r p q) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem exact_moment :
    (moment 15).1.num * 2638988580586656847123575 =
    (moment 15).1.den * 2845510083786574281361952 := by decide +kernel

/-- The finite 15-term elliptic moment lower bound, including finite
bin widths, integer coefficient rounding, cutoff and endpoint loss. -/
theorem finite_scalar : beats (lower (2^30) (2^70) 30 (2^30) 15)
    155018655 100000000 := by decide +kernel

/-- The smaller six-term grid already clears price 31/20. -/
theorem six_terms : beats (lower (2^18) (2^45) 12 (2^18) 6) 31 20 := by decide +kernel

end Erdos41.RmsEllipticScalar
#print axioms Erdos41.RmsEllipticScalar.exact_moment
#print axioms Erdos41.RmsEllipticScalar.finite_scalar
#print axioms Erdos41.RmsEllipticScalar.six_terms
