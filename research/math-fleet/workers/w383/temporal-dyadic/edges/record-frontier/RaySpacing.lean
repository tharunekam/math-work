prelude
import Restart
import UniformRays

namespace Rule30RaySpacing

open Rule30DyadicAnd (Orbit Seed Law)
open Rule30FirstDifference (cell)
open Rule30UniformRays (ray anti increasing)

private theorem update (x : Orbit) (law : Law x) (j t : Nat) :
    cell x (j+2) (t+1)=(cell x (j+2) t ^^ (cell x (j+1) t || cell x j t)) := by
  unfold cell
  rw [law]
  rw [show ((t+1:Nat):Int)-((j+2:Nat):Int)-1=(t:Int)-((j+2:Nat):Int) by omega,
    show ((t+1:Nat):Int)-((j+2:Nat):Int)=(t:Int)-((j+1:Nat):Int) by omega,
    show (t:Int)-((j+1:Nat):Int)+1=(t:Int)-(j:Int) by omega]

/-- An actual unit jump prevents subsequent cumulative growth below two sites per scale
until 2^r more scales have passed. The coordinate and all traces are those of the true seed. -/
theorem after_unit (x : Orbit) (seed : Seed x) (law : Law x) (r : Nat)
    (unit : ray x seed law (r+1)=ray x seed law r+1)
    (u : Nat) (hu:u<2^r) :
    ray x seed law (r+1)+2*u≤ray x seed law (r+1+u) := by
  let b:=ray x seed law r
  have h0 : ∀t,cell x b (t+2^r)= !cell x b t:=anti x seed law r
  have h1 : ∀t,cell x (b+1) (t+2^(r+1))= !cell x (b+1) t:=by
    rw [show b+1=ray x seed law (r+1) by exact unit.symm]
    exact anti x seed law (r+1)
  induction u with
  | zero => simp
  | succ u ih =>
    have prior:=ih (by omega)
    have grows:=increasing x seed law (r+1+u)
    have pair:=Rule30Restart.anchored (cell x) (update x law) b r h0 h1 (u+1) hu
    let e:=r+1+(u+1)
    have positive:0<2^e:=Nat.two_pow_pos _
    have gap:2^e-(2^r-(u+1))<2^e:=by omega
    have per:=Rule30NewtonOrbit.periodic_of_span pair.1 (r:=e) gap 0
    have not_at : ray x seed law e≠b+2*(u+1) := by
      intro eq
      have a:=anti x seed law e 0
      rw [eq,per] at a
      have no (w : Bool) : w ≠ !w := by cases w <;> decide
      exact no _ a
    change ray x seed law (r+1)+2*(u+1)≤ray x seed law e
    have fresh : ray x seed law (r+1+u)<ray x seed law e:=grows
    have init : ray x seed law (r+1)=b+1:=unit
    omega

end Rule30RaySpacing
#print axioms Rule30RaySpacing.after_unit
