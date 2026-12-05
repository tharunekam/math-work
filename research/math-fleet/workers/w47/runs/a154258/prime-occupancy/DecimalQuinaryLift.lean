module

prelude
public import DecimalBinaryLift
import Init.Grind
import Init.GrindInstances.Ring.Nat
import Init.Data.Int.Linear
import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Decimal

/-- Product of two operators a I + b Q, using Q²=I+Q. -/
def coeffMul (x y : Nat × Nat) : Nat × Nat :=
  (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1+x.2*y.2)

def coeffFive (x : Nat × Nat) : Nat × Nat :=
  coeffMul x (coeffMul x (coeffMul x (coeffMul x x)))

theorem actPair_compose (x y v : Nat × Nat) :
    actPair x.1 x.2 (actPair y.1 y.2 v) =
      actPair (coeffMul x y).1 (coeffMul x y).2 v := by
  apply Prod.ext <;> simp only [actPair,coeffMul] <;> grind

private def qCoeff : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 => let (a,b) := qCoeff n; (b,a+b)

private theorem shift_by_coeff (n j : Nat) :
    fibPair (n+j) = actPair (qCoeff j).1 (qCoeff j).2 (fibPair n) := by
  induction j with
  | zero => simp [qCoeff,actPair]
  | succ j hj =>
    change fibPair ((n+j)+1) = _
    rw [fibPair,hj]
    cases hc : qCoeff j with
    | mk a b =>
      cases hv : fibPair n with
      | mk x y =>
        apply Prod.ext <;> simp [qCoeff,actPair,hc,hv] <;> grind

private theorem five_periods (x : Nat × Nat) (L n : Nat)
    (h : ∀ v, fibPair (v+L)=actPair x.1 x.2 (fibPair v)) :
    fibPair (n+5*L) = actPair (coeffFive x).1 (coeffFive x).2 (fibPair n) := by
  rw [show n+5*L=((((n+L)+L)+L)+L)+L by omega,h,h,h,h,h]
  simp only [coeffFive,← actPair_compose]

set_option maxHeartbeats 1800000 in
private theorem five_binomial (m a b : Nat) :
    let c := (a,b)
    let c2 := coeffMul c c
    let c3 := coeffMul c c2
    let c4 := coeffMul c c3
    let c5 := coeffMul c c4
    coeffFive (1+m*a,m*b) =
      (1+5*m*a+10*m^2*c2.1+10*m^3*c3.1+5*m^4*c4.1+m^5*c5.1,
       5*m*b+10*m^2*c2.2+10*m^3*c3.2+5*m^4*c4.2+m^5*c5.2) := by
  apply Prod.ext <;> simp only [coeffFive,coeffMul] <;> grind

private theorem next_five_coeff (m a b : Nat) :
    ∃ u v : Nat,
      coeffFive (1+5*m+25*m*a,15*m+25*m*b) =
        (1+25*m+125*m*u,75*m+125*m*v) := by
  let c := (1+5*a,3+5*b)
  let c2 := coeffMul c c
  let c3 := coeffMul c c2
  let c4 := coeffMul c c3
  let c5 := coeffMul c c4
  refine ⟨a+2*m*c2.1+10*m^2*c3.1+25*m^3*c4.1+25*m^4*c5.1,
    b+2*m*c2.2+10*m^2*c3.2+25*m^3*c4.2+25*m^4*c5.2, ?_⟩
  have ha : 1+5*m+25*m*a = 1+(5*m)*c.1 := by dsimp [c]; grind
  have hb : 15*m+25*m*b = (5*m)*c.2 := by dsimp [c]; grind
  rw [ha,hb,five_binomial]
  apply Prod.ext
  · change 1+5*(5*m)*c.1+10*(5*m)^2*c2.1+10*(5*m)^3*c3.1+
        5*(5*m)^4*c4.1+(5*m)^5*c5.1 = _
    have hc : c.1=1+5*a := rfl
    rw [hc]
    grind
  · change 5*(5*m)*c.2+10*(5*m)^2*c2.2+10*(5*m)^3*c3.2+
        5*(5*m)^4*c4.2+(5*m)^5*c5.2 = _
    have hc : c.2=3+5*b := rfl
    rw [hc]
    grind

/-- The transition after 20·5^k indices has fixed first-order part
I + 5^(k+1) (I+3Q) modulo 5^(k+2). -/
theorem quinary_block_coefficients (k : Nat) :
    ∃ a b : Nat, ∀ n : Nat,
      fibPair (n+20*5^k) =
        actPair (1+5*5^k+25*5^k*a) (15*5^k+25*5^k*b) (fibPair n) := by
  induction k with
  | zero =>
    refine ⟨167,270,?_⟩
    intro n
    change fibPair (n+20)=actPair 4181 6765 (fibPair n)
    exact shift_by_coeff n 20
  | succ k ih =>
    obtain ⟨a,b,ha⟩ := ih
    obtain ⟨u,v,huv⟩ := next_five_coeff (5^k) a b
    refine ⟨u,v,?_⟩
    intro n
    let x := (1+5*5^k+25*5^k*a,15*5^k+25*5^k*b)
    have p := five_periods x (20*5^k) n ha
    change coeffFive x = _ at huv
    rw [huv] at p
    have shift : n+20*5^(k+1)=n+5*(20*5^k) := by rw [Nat.pow_succ]; omega
    rw [shift,p]
    congr 1 <;> simp only [Nat.pow_succ] <;> grind

theorem quinary_fibonacci_shift (k n : Nat) :
    (fibPair (n+20*5^k)).1%(25*5^k) =
      ((fibPair n).1+5*5^k*((fibPair n).1+3*(fibPair n).2))%(25*5^k) := by
  obtain ⟨a,b,h⟩ := quinary_block_coefficients k
  rw [h]
  change ((1+5*5^k+25*5^k*a)*(fibPair n).1+
    (15*5^k+25*5^k*b)*(fibPair n).2)%_ = _
  have e :
      (1+5*5^k+25*5^k*a)*(fibPair n).1+(15*5^k+25*5^k*b)*(fibPair n).2 =
      ((fibPair n).1+5*5^k*((fibPair n).1+3*(fibPair n).2))+
      (25*5^k)*(a*(fibPair n).1+b*(fibPair n).2) := by grind
  rw [e,Nat.add_mul_mod_self_left]

end A154258.Decimal

#print axioms A154258.Decimal.quinary_block_coefficients
#print axioms A154258.Decimal.quinary_fibonacci_shift
