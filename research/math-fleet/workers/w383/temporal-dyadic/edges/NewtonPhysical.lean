import NewtonOrbit
import InteriorCenter

namespace Rule30NewtonPhysical

open Rule30DyadicAnd (Orbit Seed Law)

def diag (x : Orbit) (j t : Nat) : Bool := x t ((t:Int)-(j:Int))

/-- The full moving recurrence, in physical coordinates at the right boundary. -/
theorem step (x : Orbit) (law : Law x) (j t : Nat) :
    diag x (j+2) (t+1) = (diag x (j+2) t ^^ (diag x (j+1) t || diag x j t)) := by
  unfold diag
  rw [law]
  rw [show ((t+1:Nat):Int)-((j+2:Nat):Int)-1=(t:Int)-((j+2:Nat):Int) by omega,
    show ((t+1:Nat):Int)-((j+2:Nat):Int)=(t:Int)-((j+1:Nat):Int) by omega,
    show (t:Int)-((j+1:Nat):Int)+1=(t:Int)-(j:Int) by omega]

theorem period (x : Orbit) (seed : Seed x) (law : Law x) (j r t : Nat)
    (h : Rule30NewtonEnvelope.envelope j < 2^r) :
    x (t+2^r) (((t+2^r:Nat):Int)-(j:Int)) = x t ((t:Int)-(j:Int)) := by
  apply Rule30NewtonOrbit.edge_period (diag x) _ _ (step x law) j r h t
  · intro s
    simpa [diag] using (Rule30InteriorCenter.endpoints x seed law s).2
  · intro s
    unfold diag
    rw [law]
    have edge := (Rule30InteriorCenter.endpoints x seed law s).2
    rw [show ((s+1:Nat):Int)-((1:Nat):Int)=(s:Int) by omega,edge]
    simp

end Rule30NewtonPhysical

#print axioms Rule30NewtonPhysical.step
#print axioms Rule30NewtonPhysical.period
