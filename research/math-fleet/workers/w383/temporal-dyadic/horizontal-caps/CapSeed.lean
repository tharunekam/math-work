prelude
import CapHalf

namespace Rule30CapSeed
open Rule30BlackWitness (Orbit Law)
open Rule30CapDepth (LeftCone)
open Rule30CapBalance (Anchored)

def Seed (x : Orbit) := ∀z : Int,x 0 z=decide (z=0)

theorem cone (x : Orbit) (seed:Seed x) (law:Law x) : LeftCone x := by
  intro t z outside
  induction t generalizing z with
  | zero => rw [seed,decide_eq_false (by omega)]
  | succ t ih =>
    rw [law,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)]
    rfl

theorem anchor (x : Orbit) (seed:Seed x) (law:Law x) : Anchored x := by
  intro t
  induction t with
  | zero => simpa using seed 0
  | succ t ih =>
    rw [law,cone x seed law t _ (by omega),cone x seed law t _ (by omega),
      show -((t+1:Nat):Int)+1= -(t:Int) by omega,ih]
    rfl

end Rule30CapSeed
#print axioms Rule30CapSeed.cone
#print axioms Rule30CapSeed.anchor
