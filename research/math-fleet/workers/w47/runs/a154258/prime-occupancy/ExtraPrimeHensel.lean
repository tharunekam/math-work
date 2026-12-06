module

prelude
public import DecimalQuinaryLift
import Init.Grind
import Init.GrindInstances.Ring.Nat
import Init.Data.Int.Linear
import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Decimal

def coefficientPower (x : Nat × Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | j+1 => coeffMul x (coefficientPower x j)

private def triangular : Nat → Nat
  | 0 => 0
  | j+1 => triangular j+j

private theorem triangular_odd (r : Nat) : triangular (2*r+1)=(2*r+1)*r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have e : 2*(r+1)+1=(2*r+1)+2 := by omega
    rw [e]
    change triangular ((2*r+1)+1)+(2*r+1+1)=_
    rw [triangular,ih]
    grind

/-- The second-order binomial formula with an integral nonnegative
remainder. It works for any number of steps, including zero. -/
private theorem quadratic_expansion (m : Nat) (u : Nat × Nat) (j : Nat) :
    ∃ v : Nat × Nat, coefficientPower (1+m*u.1,m*u.2) j =
      (1+j*m*u.1+triangular j*m^2*(coeffMul u u).1+m^3*v.1,
         j*m*u.2+triangular j*m^2*(coeffMul u u).2+m^3*v.2) := by
  induction j with
  | zero => exact ⟨(0,0),by simp [coefficientPower,triangular]⟩
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    let c := coeffMul u (coeffMul u u)
    let d := coeffMul u v
    refine ⟨(v.1+triangular j*c.1+m*d.1,v.2+triangular j*c.2+m*d.2),?_⟩
    rw [coefficientPower,hv,triangular]
    apply Prod.ext <;> simp only [c,d,coeffMul] <;> grind

private theorem odd_power_step (r M a b x y : Nat) :
    let p := 2*r+1
    ∃ h i : Nat,
      coefficientPower (1+p*M*a+p^2*M*x,p*M*b+p^2*M*y) p =
        (1+p^2*M*a+p^3*M*h,p^2*M*b+p^3*M*i) := by
  let p := 2*r+1
  let u := (a+p*x,b+p*y)
  obtain ⟨v,hv⟩ := quadratic_expansion (p*M) u p
  have e : (1+p*M*a+p^2*M*x,p*M*b+p^2*M*y)=(1+(p*M)*u.1,(p*M)*u.2) := by
    apply Prod.ext <;> dsimp [u] <;> grind
  have ht : triangular p=p*r := triangular_odd r
  rw [ht] at hv
  refine ⟨x+M*r*(coeffMul u u).1+M^2*v.1,y+M*r*(coeffMul u u).2+M^2*v.2,?_⟩
  change coefficientPower (1+p*M*a+p^2*M*x,p*M*b+p^2*M*y) p=_
  rw [e,hv]
  apply Prod.ext
  · change 1+p*(p*M)*u.1+(p*r)*(p*M)^2*(coeffMul u u).1+(p*M)^3*v.1=_
    have h : u.1=a+p*x := rfl
    rw [h]
    grind
  · change p*(p*M)*u.2+(p*r)*(p*M)^2*(coeffMul u u).2+(p*M)^3*v.2=_
    have h : u.2=b+p*y := rfl
    rw [h]
    grind

private theorem repeat_coefficient_shift (x : Nat × Nat) (L n j : Nat)
    (step : ∀ z, fibPair (z+L)=actPair x.1 x.2 (fibPair z)) :
    fibPair (n+j*L) =
      actPair (coefficientPower x j).1 (coefficientPower x j).2 (fibPair n) := by
  induction j with
  | zero => simp [coefficientPower,actPair]
  | succ j ih =>
    rw [Nat.succ_mul,←Nat.add_assoc n (j*L) L,step,ih,actPair_compose]
    rfl

/-- An odd block period with linear part (a,b) lifts through every
odd power, preserving that same first-order part modulo the base. -/
theorem odd_fibonacci_block_lift (r L a b : Nat)
    (step : ∀ n, fibPair (n+L)=actPair (1+(2*r+1)*a) ((2*r+1)*b) (fibPair n))
    (k : Nat) :
    let p := 2*r+1
    ∃ x y : Nat, ∀ n, fibPair (n+L*p^k) =
      actPair (1+p*p^k*a+p^2*p^k*x) (p*p^k*b+p^2*p^k*y) (fibPair n) := by
  let p := 2*r+1
  induction k with
  | zero =>
    refine ⟨0,0,?_⟩
    intro n
    simpa only [Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using step n
  | succ k ih =>
    obtain ⟨x,y,h⟩ := ih
    obtain ⟨u,v,huv⟩ := odd_power_step r (p^k) a b x y
    let w := (1+p*p^k*a+p^2*p^k*x,p*p^k*b+p^2*p^k*y)
    change coefficientPower w p=_ at huv
    refine ⟨u,v,?_⟩
    intro n
    have t := repeat_coefficient_shift w (L*p^k) n p h
    rw [huv] at t
    change fibPair (n+L*p^(k+1))=_
    rw [show n+L*p^(k+1)=n+p*(L*p^k) by rw [Nat.pow_succ]; grind,t]
    congr 1 <;> simp only [Nat.pow_succ] <;> grind

/-- A power of the Fibonacci transition can be calculated once and reused
for all indices, including the explicit period modulo 13. -/
private theorem shift_twenty_eight (n : Nat) :
    fibPair (n+28)=actPair 196418 317811 (fibPair n) := by
  have step (z : Nat) : fibPair (z+1)=actPair 0 1 (fibPair z) := by
    cases h : fibPair z with
    | mk x y => simp [fibPair,actPair,h]
  exact repeat_coefficient_shift (0,1) 1 n 28 step

theorem thirteen_fibonacci_block_lift (k : Nat) :
    ∃ x y : Nat, ∀ n, fibPair (n+28*13^k) =
      actPair (1+13*13^k*15109+13^2*13^k*x)
        (13*13^k*24447+13^2*13^k*y) (fibPair n) := by
  exact odd_fibonacci_block_lift 6 28 15109 24447 shift_twenty_eight k

end A154258.Decimal

#print axioms A154258.Decimal.odd_fibonacci_block_lift

#print axioms A154258.Decimal.thirteen_fibonacci_block_lift
