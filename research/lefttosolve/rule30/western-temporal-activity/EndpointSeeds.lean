prelude
import SingletonSegment

namespace Rule30EndpointSeeds
open Rule30Packed (next read)
open Rule30SingletonSegment (advance)
open Rule30SharpFlipTransfer (Orbit Law flips)
open Rule30PairTransfer (pairs)

def orbit (row : Nat) (offset : Int) (t : Nat) (z : Int) : Bool :=
  read (advance t row) (z+offset+(t:Int))

private theorem advance_succ (row t : Nat) : advance (t+1) row=next (advance t row) := by
  induction t generalizing row with
  | zero => rfl
  | succ t ih => exact ih (next row)

theorem orbit_law (row : Nat) (offset : Int) : Law (orbit row offset) := by
  intro t z
  unfold orbit
  rw [advance_succ, Rule30Packed.read_next]
  rw [show z+offset+((t+1:Nat):Int)-2=(z-1)+offset+(t:Int) by omega,
    show z+offset+((t+1:Nat):Int)-1=z+offset+(t:Int) by omega,
    show z+offset+((t+1:Nat):Int)=(z+1)+offset+(t:Int) by omega]
  rfl

/-- Black sites −13, −7, and 7 at time zero. -/
def flipSeed : Orbit := orbit 0x100041 13

/-- Black sites −19,−18,−14,−13,−10,−8,−7,−6,6,9,10,12 at time zero. -/
def pairSeed : Orbit := orbit 0xb2003a63 19

theorem flip_endpoint :
    flips flipSeed 0 0 8=0 ∧ flips flipSeed 0 (-1) 8=2 ∧
    flips flipSeed 0 (-3) 8=4 ∧ flips flipSeed 0 (-6) 8=8 := by decide

theorem pair_endpoint :
    pairs pairSeed 0 0 13=0 ∧ pairs pairSeed 0 (-1) 13=1 ∧
    pairs pairSeed 0 (-3) 13=3 ∧ pairs pairSeed 0 (-6) 13=6 := by decide

end Rule30EndpointSeeds
#print axioms Rule30EndpointSeeds.orbit_law
#print axioms Rule30EndpointSeeds.flip_endpoint
#print axioms Rule30EndpointSeeds.pair_endpoint
