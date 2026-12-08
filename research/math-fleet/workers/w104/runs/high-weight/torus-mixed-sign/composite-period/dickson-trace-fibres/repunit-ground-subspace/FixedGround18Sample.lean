import PackedWitness
namespace MathFleet.W104.FixedGround18Sample
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 18 9 2 19 (2^18) = 2 := by decide +kernel

def points : List Nat := [0, 584, 4169, 4609, 585, 1]
def inverse : Nat → Nat := invAt [(1,1),(584,4168),(585,4609),(4168,584),(4169,4608),(4608,4169),(4609,585)]
theorem witness15 : 6 ≤ diffUnif 18 15 := by
  have h : points.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 18 9 18 15 1 points inverse
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness15
end MathFleet.W104.FixedGround18Sample
