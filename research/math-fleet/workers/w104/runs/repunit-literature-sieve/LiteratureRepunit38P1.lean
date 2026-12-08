import PackedWitness
namespace MathFleet.W104.LiteratureRepunit38P1
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 38 188985640551 2 39 (2^38) = 2 := by decide +kernel

def points0 : List Nat := [107438456, 107438457, 27808931756, 27808931757, 26110677024, 26110677025]
def inverse0 : Nat → Nat := invAt [(1,1),(1843122060,322263550),(1843122061,79135617621),(26075345240,92001715219),(26075345241,32088187762),(27916107476,6118683575),(27916107477,86238898261)]
theorem witness0 : 6 ≤ diffUnif 38 69905 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 38 188985640551 38 69905 6441107498 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

def points1 : List Nat := [1843122060, 1843122061, 26075345240, 26075345241, 27916107476, 27916107477]
def inverse1 : Nat → Nat := invAt [(1,1),(1843122060,322263550),(1843122061,79135617621),(26075345240,92001715219),(26075345241,32088187762),(27916107476,6118683575),(27916107477,86238898261)]
theorem witness1 : 6 ≤ diffUnif 38 15 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 38 188985640551 38 15 1892 points1 inverse1
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness1

def points2 : List Nat := [2044824415, 2044824414, 92034672039, 92034672038, 87742466247, 87742466246]
def inverse2 : Nat → Nat := invAt [(1,1),(4301942112,77614625045),(4301942113,77427841554),(86238708632,77616143199),(86238708633,2123431207),(90535112440,86207453973),(90535112441,31906651375)]
theorem witness2 : 6 ≤ diffUnif 38 449389 := by
  have h : (points2).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 38 188985640551 38 449389 79101802798 points2 inverse2
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness2

def points3 : List Nat := [4301942112, 4301942113, 86238708632, 86238708633, 90535112440, 90535112441]
def inverse3 : Nat → Nat := invAt [(1,1),(4301942112,77614625045),(4301942113,77427841554),(86238708632,77616143199),(86238708633,2123431207),(90535112440,86207453973),(90535112441,31906651375)]
theorem witness3 : 6 ≤ diffUnif 38 7 := by
  have h : (points3).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 38 188985640551 38 7 366 points3 inverse3
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness3

def points4 : List Nat := [0, 1, 6, 7, 20, 21]
def inverse4 : Nat → Nat := invAt [(1,1),(6,77310591249),(7,85900657018),(18,25770197099),(19,92216985793),(20,90195689833),(21,83443955679)]
theorem witness4 : 6 ≤ diffUnif 38 1 := by
  have h : (points4).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 38 188985640551 38 1 1 points4 inverse4
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness4
end MathFleet.W104.LiteratureRepunit38P1
