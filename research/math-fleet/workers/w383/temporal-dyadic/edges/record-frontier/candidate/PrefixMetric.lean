prelude
import UniformRays

namespace Rule30PrefixMetric

open Rule30DyadicAnd (Orbit Seed Law)
open Rule30FirstDifference (cell)
open Rule30UniformRays (ray anti spec)

private theorem multi (f : Nat → Bool) (p : Nat) (period : ∀t,f (t+p)=f t)
    (t k : Nat) : f (t+p*k)=f t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,period,ih]

/-- The first differing right coordinate depends only on the 2-adic valuation
of the time lag. This gives the row-prefix distance in the embedded odometer. -/
theorem agreement (x : Orbit) (seed : Seed x) (law : Law x) (t n r k : Nat) :
    (∀j,j<n → cell x j (t+2^r*(2*k+1))=cell x j t) ↔ n≤ray x seed law r := by
  let p:=2^r
  let e:=ray x seed law r
  have a : ∀u,cell x e (u+p)= !cell x e u:=anti x seed law r
  have twice (u : Nat) : cell x e (u+(p+p))=cell x e u := by
    rw [←Nat.add_assoc,a,a,Bool.not_not]
  have expand : 2^r*(2*k+1)=(p+p)*k+p := by
    change p*(2*k+1)=(p+p)*k+p
    calc p*(2*k+1)=p*(2*k)+p := by rw [Nat.mul_add,Nat.mul_one]
         _=(p*2)*k+p := by rw [Nat.mul_assoc]
         _=(p+p)*k+p := by rw [Nat.mul_two]
  have d : cell x e (t+2^r*(2*k+1))= !cell x e t := by
    rw [expand,←Nat.add_assoc,a,multi _ _ twice]
  constructor
  · intro all
    apply Classical.byContradiction; intro bad
    have he:e<n:=by dsimp [e]; omega
    have same:=all e he
    rw [same] at d
    cases h:cell x e t <;> simp_all
  · intro bound j hj
    have earlier:j<ray x seed law r:=by omega
    exact multi _ _ ((spec x seed law r).2.2.2 j earlier) t (2*k+1)

end Rule30PrefixMetric
#print axioms Rule30PrefixMetric.agreement
