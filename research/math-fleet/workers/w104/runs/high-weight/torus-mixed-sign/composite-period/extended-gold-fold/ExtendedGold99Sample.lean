import PackedWitness
namespace MathFleet.W104.ExtendedGold99Sample
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 30 3 2 31 (2^30) = 2 := by decide +kernel

def points : List Nat := [1002081490, 1002081491, 753656431, 753656430, 942439088, 942439089]
def inverse : Nat → Nat := invAt [(1,1),(60225122,413630174),(60225123,340652515),(348625118,511869772),(348625119,702379809),(391212732,424410871),(391212733,890515112)]
theorem witness : 6 ≤ diffUnif 30 2097217 := by
  have h : points.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 2097217 659394134 points inverse
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness
end MathFleet.W104.ExtendedGold99Sample
