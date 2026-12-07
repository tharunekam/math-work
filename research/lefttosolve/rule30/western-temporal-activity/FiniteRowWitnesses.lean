prelude
import PackedOrbit
import FlipTransfer
import CoreWindowCharging

namespace Rule30FiniteRowWitness
open Rule30Packed (next read read_next)
open Rule30SharpFlipTransfer (Orbit Law bit)
open Rule30WindowSum (total)

def evolve (seed : Nat) : Nat → Nat
  | 0=>seed
  | n+1=>next (evolve seed n)

def orbit (seed t : Nat) (z : Int) := read (evolve seed t) (z+(t:Int))
theorem genuine (seed : Nat) : Law (orbit seed) := by
  intro t z
  unfold orbit
  rw [evolve,read_next,show z+((t+1:Nat):Int)-2=z-1+(t:Int) by omega,
    show z+((t+1:Nat):Int)-1=z+(t:Int) by omega,
    show z+((t+1:Nat):Int)=z+1+(t:Int) by omega]
  rfl

def ever (seed : Nat) (z : Int) : Nat → Bool
  | 0=>false
  | h+1=>ever seed z h || orbit seed h z

/-- Finite spatial support at every age for every packed input. -/
theorem supported (seed d : Nat) (hs : seed<2^d) (t : Nat) (z : Int)
    (outside : z < -(t:Int) ∨ (d:Int)+(t:Int)≤z) : orbit seed t z = false := by
  induction t generalizing z with
  | zero =>
    unfold orbit Rule30Packed.read
    rw [show z+((0:Nat):Int)=z by omega,evolve]
    by_cases neg : z<0
    · rw [if_neg (by omega)]
    · rw [if_pos (by omega)]
      apply Nat.testBit_lt_two_pow
      have dz:d≤z.toNat := by omega
      exact Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) dz)
  | succ t ih =>
    rw [genuine seed t z,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)]
    rfl

def counts (seed d h : Nat) : Nat × Nat :=
  let loc := fun i : Nat=>(i:Int)-(h:Int)
  (total (fun i=>bit (orbit seed h (loc i) && ever seed (loc i) h)) (d+2*h),
   total (fun i=>bit (orbit seed h (loc i))) (d+2*h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Each integer encodes the stated finite west-to-east word in little-endian
order. These are actual full-line configurations realizing all nine fractions. -/
theorem witnesses :
    counts 1 1 1=(1,3) ∧ counts 1 1 2=(1,3) ∧ counts 7 3 3=(2,4) ∧
    counts 1 1 4=(2,4) ∧ counts 15691 14 5=(4,7) ∧ counts 1 1 6=(3,5) ∧
    counts 59 6 7=(4,6) ∧ counts 1081 11 8=(4,6) ∧ counts 1959 11 9=(6,8) := by
  decide +kernel
end Rule30FiniteRowWitness
#print axioms Rule30FiniteRowWitness.genuine
#print axioms Rule30FiniteRowWitness.supported
#print axioms Rule30FiniteRowWitness.witnesses
