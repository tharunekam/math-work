import PackedWitness
namespace MathFleet.W104.WeightThreeGround48Sample
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 48 139094638200689 2 49 (2^48) = 2 := by decide +kernel

def points0 : List Nat := [120736180855698, 120736180855699, 515752083758, 515752083759, 118396892090178, 118396892090179]
def inverse0 : Nat → Nat := invAt [(1,1),(7015721725136,7818649777184),(7015721725137,22239662840414),(118568906280556,7735557369429),(118568906280557,23364926376152),(120632747729596,134084908664674),(120632747729597,547270083701)]
theorem witness0 : 6 ≤ diffUnif 48 11 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 48 139094638200689 48 11 1168569352668 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

def points1 : List Nat := [7011177701594, 7011177701595, 23368924086036, 23368924086037, 1636722032598, 1636722032599]
def inverse1 : Nat → Nat := invAt [(1,1),(7823265996556,23366445861645),(7823265996557,117291380362769),(21034244415438,118451258298778),(21034244415439,119434553240731),(22248271839426,21294771536168),(22248271839427,140651697179608)]
theorem witness1 : 6 ≤ diffUnif 48 1525213 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 48 139094638200689 48 1525213 6650418274895 points1 inverse1
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness1
end MathFleet.W104.WeightThreeGround48Sample
