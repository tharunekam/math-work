module
prelude
public import SecondAngularOffset
public import GeometricPowerMoment
public import GeometricCellOrientation

@[expose] public section
namespace Erdos41.SecondAngularPolynomial
open GeometricPowerMoment SecondAngularOffset SignedCellSequence GeometricCellOrientation

private theorem term (a b M d k : Nat) (dm : d≤M) (k9 : k≤9) :
    atom a b M k d=b^(9*(M-d))*(a^d)^k*(b^d)^(9-k) := by
  unfold atom
  rw [←Nat.pow_mul a d k,←Nat.pow_mul b d (9-k)]
  rw [Nat.mul_comm d k]
  have ex : 9*M-k*d=9*(M-d)+d*(9-k) := by
    have ka : k+(9-k)=9 := by omega
    have da : d+(M-d)=M := by omega
    have x := congrArg (d*·) ka
    have y := congrArg (9*·) da
    rw [Nat.mul_add,Nat.mul_comm d k,Nat.mul_comm d 9] at x
    rw [Nat.mul_add] at y
    omega
  rw [ex,Nat.pow_add]
  grind

/-- Positive decomposition of the five signed monomials in the second
binomial approximation of the angular kernel. -/
theorem cell (a b M d : Nat) (ab : a≤b) (dm : d≤M) :
    weight a b M d+atom a b M 5 d+6*atom a b M 7 d=
      8*atom a b M 1 d+4*atom a b M 3 d+3*atom a b M 9 d := by
  let u := a^d
  let v := b^d
  let G := b^(9*(M-d))
  rw [term a b M d 5 dm (by decide),term a b M d 7 dm (by decide),
    term a b M d 1 dm (by decide),term a b M d 3 dm (by decide),term a b M d 9 dm (by decide)]
  let y := v^2-u^2
  have uv : u≤v := Nat.pow_le_pow_left ab d
  have eq : v^2=u^2+y := by have s := Nat.pow_le_pow_left uv 2; dsimp only [y]; omega
  change G*u*(8*(v^4)^2+4*(u^2*y)*v^4+3*(u^2*y)^2)+G*u^5*v^4+6*(G*u^7*v^2)=
    8*(G*u^1*v^8)+4*(G*u^3*v^6)+3*(G*u^9*v^0)
  have v4 : v^4=(v^2)^2 := by grind
  have v6 : v^6=(v^2)^3 := by grind
  have v8 : v^8=(v^2)^4 := by grind
  rw [v4,v6,v8,eq]
  grind

theorem sumCells (a b M n : Nat) (ab : a≤b) (nm : n≤M+1) :
    let S := fun k => total (atom a b M k) n
    total (weight a b M) n+S 5+6*S 7=8*S 1+4*S 3+3*S 9 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have old := ih (by omega)
    have one := cell a b M n ab (by omega)
    dsimp only at old ⊢
    simp only [total]
    omega

theorem zeroCharge (a b M : Nat) : weight a b M 0=8*b^(9*M) := by
  simp [weight,SecondAngularKernel.numerator,Nat.mul_comm]

theorem shape (f : Nat → Nat) (n : Nat) :
    2*total f (n+1)=oriented f (n+1)+f 0 := by
  induction n with
  | zero => simp [oriented,total]; omega
  | succ n ih =>
    change 2*(total f (n+1)+f (n+1)) =
      (oriented f (n+1)+(if n+1=0 then 1 else 2)*f (n+1))+f 0
    simp only [Nat.add_one_ne_zero,if_false,Nat.mul_add,ih]
    omega

end Erdos41.SecondAngularPolynomial
#print axioms Erdos41.SecondAngularPolynomial.sumCells
#print axioms Erdos41.SecondAngularPolynomial.zeroCharge
