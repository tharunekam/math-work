prelude
import UniformRays
import LagDerivative

namespace Rule30FrontierParity

open Rule30DyadicAnd (Orbit Seed Law)
open Rule30FirstDifference (cell)
open Rule30UniformRays (ray anti increasing)
open Rule30LagDerivative (delta parity)

/-- Exact criterion for the next doubling of the true right prefix to occur one site later. -/
theorem unit_iff_odd (x : Orbit) (seed : Seed x) (law : Law x) (r : Nat) :
    (ray x seed law (r+1)=ray x seed law r+1) ↔
      parity (fun i=> !cell x (ray x seed law r-1) i) (2^r)=true := by
  let j:=ray x seed law r-1
  have pos:0<ray x seed law r:=(Rule30UniformRays.spec x seed law r).1
  have same:j+1=ray x seed law r:=by dsimp [j]; omega
  have source : ∀t,cell x (j+1) (t+2^r)= !cell x (j+1) t := by
    rw [same]; exact anti x seed law r
  have low:= (Rule30UniformRays.spec x seed law r).2.2.2 j (by dsimp [j]; omega)
  have h:=Rule30LagDerivative.doubled (cell x) (Rule30FirstDifference.step x law) (2^r) j source low 0
  have double : 2*(2^r)=2^(r+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  unfold delta at h
  simp only [Nat.zero_add,double] at h
  change (ray x seed law (r+1)=ray x seed law r+1) ↔ parity (fun i=> !cell x j i) (2^r)=true
  rw [←h]
  have inc:=increasing x seed law r
  by_cases unit:ray x seed law (r+1)=ray x seed law r+1
  · have eq:j+2=ray x seed law (r+1):=by omega
    have anti0:=anti x seed law (r+1) 0
    simp only [Nat.zero_add] at anti0
    rw [eq,anti0]
    cases cell x (ray x seed law (r+1)) 0 <;> simp [unit]
  · have small:j+2<ray x seed law (r+1):=by omega
    have per:=(Rule30UniformRays.spec x seed law (r+1)).2.2.2 _ small 0
    simp only [Nat.zero_add] at per
    rw [per,Bool.xor_self]; simp [unit]

end Rule30FrontierParity
#print axioms Rule30FrontierParity.unit_iff_odd
