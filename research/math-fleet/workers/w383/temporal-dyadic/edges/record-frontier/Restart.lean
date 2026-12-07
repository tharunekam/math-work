prelude
import NewtonInterpolation

namespace Rule30Restart

open Rule30NewtonOrbit (Span integrate disjoin)
open Rule30NewtonEnvelope (maxOr power_frontier next_frontier)

theorem two_cells (R : Nat → Nat → Bool)
    (rule : ∀j t,R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (j r d : Nat) (large : 2≤d) (small : d≤2^r)
    (left : Span (2^r-d) (R j)) (right : Span (2^r) (R (j+1))) :
    Span (2^(r+1)-(d-1)) (R (j+2)) ∧ Span (2^(r+1)) (R (j+3)) := by
  have pow : 2^(r+1)=2^r+2^r := by rw [Nat.pow_succ]; omega
  have cap : maxOr (2^r) (2^r-d)+1=2^(r+1)-(d-1) := by
    rw [power_frontier (r:=r) (by omega),pow]; omega
  have first:=integrate (disjoin right left) (rule j)
  rw [cap] at first
  have lower:2^r≤2^(r+1)-(d-1):=by omega
  have upper:2^(r+1)-(d-1)<2^(r+1):=by omega
  have cap2 : maxOr (2^(r+1)-(d-1)) (2^r)+1=2^(r+1) := by
    rw [next_frontier lower upper]; omega
  have second:=integrate (disjoin first right) (rule (j+1))
  rw [cap2] at second
  exact ⟨first,second⟩

/-- A new dyadic period created just one cell after the last one gives a local Newton
bound up to 2^r−1 subsequent scales, uniformly in all preceding orbit data. -/
theorem anchored (R : Nat → Nat → Bool)
    (rule : ∀j t,R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (base r : Nat)
    (left : ∀t,R base (t+2^r)= !R base t)
    (right : ∀t,R (base+1) (t+2^(r+1))= !R (base+1) t)
    (u : Nat) (hu:u<2^r) :
    Span (2^(r+1+u)-(2^r-u)) (R (base+2*u)) ∧
      Span (2^(r+1+u)) (R (base+2*u+1)) := by
  induction u with
  | zero =>
    have p:2^(r+1)-2^r=2^r:=by rw [Nat.pow_succ]; omega
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,p] using
      And.intro (Rule30NewtonInterpolation.anti_span _ r left)
        (Rule30NewtonInterpolation.anti_span _ (r+1) right)
  | succ u ih =>
    have prev:=ih (by omega)
    have dom:2^r≤2^(r+1+u) := Nat.pow_le_pow_right (by decide) (by omega)
    have q:=two_cells R rule (base+2*u) (r+1+u) (2^r-u) (by omega) (by omega) prev.1 prev.2
    have a:base+2*u+2=base+2*(u+1):=by omega
    have b:base+2*u+3=base+2*(u+1)+1:=by omega
    have d:2^r-u-1=2^r-(u+1):=by omega
    simpa only [a,b,d,Nat.add_assoc] using q

end Rule30Restart
#print axioms Rule30Restart.two_cells
#print axioms Rule30Restart.anchored
