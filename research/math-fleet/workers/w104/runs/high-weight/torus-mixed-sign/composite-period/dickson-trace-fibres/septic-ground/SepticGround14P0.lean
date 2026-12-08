import PackedWitness
namespace MathFleet.W104.SepticGround14P0
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 14 33 2 15 (2^14) = 2 := by decide +kernel

def points0 : List Nat := [3374, 3375, 4288, 4289, 7662, 7663]
def inverse0 : Nat → Nat := invAt [(1,1),(3374,14834),(3375,9559),(4288,5244),(4289,10547),(7662,6150),(7663,13507)]
theorem witness0 : 6 ≤ diffUnif 14 7 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 7 9558 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.SepticGround14P0
