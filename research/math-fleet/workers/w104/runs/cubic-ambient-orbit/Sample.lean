import PackedWitness

namespace MathFleet.W104.CubicAmbientOrbit
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model32 : packedPow 32 4294967437 2 33 (2^32) = 2 := by decide +kernel

theorem model34 : packedPow 34 17179869211 2 35 (2^34) = 2 := by decide +kernel

theorem model36 : packedPow 36 68719476789 2 37 (2^36) = 2 := by decide +kernel

theorem model38 : packedPow 38 274877907043 2 39 (2^38) = 2 := by decide +kernel

theorem model40 : packedPow 40 1099511627833 2 41 (2^40) = 2 := by decide +kernel

def points0 : List Nat := [4285493012, 4285493013, 4087850790, 4087850791, 3584612453, 3584612452]
def inverse0 : Nat → Nat := invAt [(1,1),(214485042,3080284087),(214485043,3362035561),(638549826,3575315332),(638549827,2564280087),(717731696,1363558017),(717731697,3821719372)]
theorem witness0 : 6 ≤ diffUnif 32 11 := by
  have h : points0.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 32 4294967437 32 11 3800183003 points0 inverse0
    (by decide) (by decide) model32 (by decide +kernel)
#print axioms witness0

def points182 : List Nat := [3224104695, 3224104694, 10822636642, 10822636643, 8988183998, 8988183999]
def inverse182 : Nat → Nat := invAt [(1,1),(2460522972,14652354020),(2460522973,8244020477),(9751739028,8661264397),(9751739029,8407985708),(12206941000,7985609979),(12206941001,9236496908)]
theorem witness182 : 6 ≤ diffUnif 34 32771 := by
  have h : points182.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 34 17179869211 34 32771 9288072279 points182 inverse182
    (by decide) (by decide) model34 (by decide +kernel)
#print axioms witness182

def points446 : List Nat := [258216403, 258216402, 35382172897, 35382172896, 39536341569, 39536341568]
def inverse446 : Nat → Nat := invAt [(1,1),(4437421728,9135935259),(4437421729,45737879740),(35225144626,58203745460),(35225144627,63682677827),(39659807634,38697083680),(39659807635,40248953954)]
theorem witness446 : 6 ≤ diffUnif 36 393217 := by
  have h : points446.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 36 68719476789 36 393217 19849786013 points446 inverse446
    (by decide) (by decide) model36 (by decide +kernel)
#print axioms witness446

def points592 : List Nat := [169906123759, 169906123758, 69947609326, 69947609327, 142826286537, 142826286536]
def inverse592 : Nat → Nat := invAt [(1,1),(29228899878,251717938474),(29228899879,253691572323),(210590760230,105111102952),(210590760231,245020971652),(239545246464,180739832616),(239545246465,36270607474)]
theorem witness592 : 6 ≤ diffUnif 38 515 := by
  have h : points592.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 38 274877907043 38 515 36307178619 points592 inverse592
    (by decide) (by decide) model38 (by decide +kernel)
#print axioms witness592

def points926 : List Nat := [33841466419, 33841466418, 1087325802806, 1087325802807, 556285913280, 556285913281]
def inverse926 : Nat → Nat := invAt [(1,1),(535471225334,348250987769),(535471225335,94336749681),(577205609714,180013063701),(577205609715,730522655017),(1077108858116,477267816137),(1077108858117,1086177689744)]
theorem witness926 : 6 ≤ diffUnif 40 131 := by
  have h : points926.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 40 1099511627833 40 131 646486850653 points926 inverse926
    (by decide) (by decide) model40 (by decide +kernel)
#print axioms witness926

end MathFleet.W104.CubicAmbientOrbit
