module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Nat
public import Init.Omega
public import Init.Data.Nat.Div.Lemmas
public import RefinedEllipticScalar

@[expose] public section
namespace Erdos41.RationalNormRefinement
open RefinedEllipticScalar (accuracy)

structure Direction where
  numerator : Nat
  denominator : Nat
  error : Nat

def step (a b : Nat) (g : Direction) : Direction :=
  ⟨2*b*g.numerator*g.denominator,
   b*g.denominator^2+a*g.numerator^2,
   b*g.error^2⟩

def iterate (a b : Nat) : Nat → Direction
  | 0 => ⟨1,1,b-a⟩
  | j+1 => step a b (iterate a b j)

def valid (a b k : Nat) (g : Direction) : Prop :=
  a*g.numerator^2+g.error=b*g.denominator^2 ∧ k*g.error≤b*g.denominator^2

theorem preserve (a b k : Nat) (positive : 0<k) (g : Direction)
    (h : valid a b k g) : valid a b ((2*k-1)^2) (step a b g) := by
  obtain ⟨old,small⟩ := h
  let x := g.numerator
  let y := g.denominator
  let e := g.error
  change a*x^2+e=b*y^2 at old
  change k*e≤b*y^2 at small
  change a*(2*b*x*y)^2+b*e^2=b*(b*y^2+a*x^2)^2 ∧
    (2*k-1)^2*(b*e^2)≤b*(b*y^2+a*x^2)^2
  constructor
  · calc
      a*(2*b*x*y)^2+b*e^2 = b*(4*(a*x^2)*(b*y^2)+e^2) := by grind
      _ = b*(b*y^2+a*x^2)^2 := by rw [←old]; grind
  · have unit : 2*k-1+1=2*k := Nat.sub_add_cancel (by omega)
    have eq : (2*k-1)*e+e=2*(k*e) := calc
      (2*k-1)*e+e = (2*k-1+1)*e := by rw [Nat.add_mul,Nat.one_mul]
      _ = 2*(k*e) := by rw [unit,Nat.mul_assoc]
    have lift : (2*k-1)*e≤b*y^2+a*x^2 := by omega
    calc
      (2*k-1)^2*(b*e^2) = b*((2*k-1)*e)^2 := by grind
      _ ≤ b*(b*y^2+a*x^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lift 2)

private theorem acc_pos (j : Nat) : 0<accuracy j := by
  induction j with
  | zero => decide
  | succ j ih =>
    unfold accuracy
    exact Nat.pow_pos (by omega)

theorem valid_at (a b : Nat) (ab : a≤b) (ba : b≤2*a) (j : Nat) :
    valid a b (accuracy j) (iterate a b j) := by
  induction j with
  | zero =>
    change a*1^2+(b-a)=b*1^2 ∧ 2*(b-a)≤b*1^2
    simp only [Nat.one_pow,Nat.mul_one]
    omega
  | succ j ih => exact preserve a b (accuracy j) (acc_pos j) _ ih

end Erdos41.RationalNormRefinement
#print axioms Erdos41.RationalNormRefinement.preserve
#print axioms Erdos41.RationalNormRefinement.valid_at
