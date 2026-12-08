import PackedWitness
namespace MathFleet.W104.DualRepunit24P0
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 24 135 2 25 (2^24) = 2 := by decide +kernel

def points0 : List Nat := [6638092, 6638093, 9615840, 9615841, 16249836, 16249837]
def inverse0 : Nat → Nat := invAt [(1,1),(6638092,6031798),(6638093,15687833),(9615840,13622710),(9615841,8816940),(16249836,1101156),(16249837,15397072)]
theorem witness0 : 6 ≤ diffUnif 24 1023 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 24 135 24 1023 322189 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

def points1 : List Nat := [2692808, 2692809, 13888208, 13888209, 16448536, 16448537]
def inverse1 : Nat → Nat := invAt [(1,1),(2692808,2692809),(2692809,2692808),(13888208,9112042),(13888209,16448537),(16448536,9112043),(16448537,13888209)]
theorem witness1 : 6 ≤ diffUnif 24 255 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 24 135 24 255 0 points1 inverse1
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness1
end MathFleet.W104.DualRepunit24P0
