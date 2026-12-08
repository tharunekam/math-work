import PackedWitness
namespace MathFleet.W104.NonGroundPeriod18Sample
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 18 9 2 19 (2^18) = 2 := by decide +kernel

def points4 : List Nat := [236324, 236325, 47012, 47013, 664, 665]
def inverse4 : Nat → Nat := invAt [(1,1),(46396,122699),(46397,49885),(208000,91283),(208001,13679),(235964,88253),(235965,166932)]
theorem witness4 : 6 ≤ diffUnif 18 43949 := by
  have h : (points4).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 18 9 18 43949 62335 points4 inverse4
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness4

def points5 : List Nat := [164442, 164443, 83736, 83737, 65205, 65204]
def inverse5 : Nat → Nat := invAt [(1,1),(113068,165501),(113069,173327),(163054,1830),(163055,170229),(247106,211444),(247107,121125)]
theorem witness5 : 6 ≤ diffUnif 18 109184 := by
  have h : (points5).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 18 9 18 109184 154702 points5 inverse5
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness5
end MathFleet.W104.NonGroundPeriod18Sample
