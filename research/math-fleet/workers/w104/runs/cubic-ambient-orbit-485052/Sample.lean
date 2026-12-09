import PackedWitness

namespace MathFleet.W104.CubicAmbientOrbit485052
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model48 : packedPow 48 281474976710701 2 49 (2^48) = 2 := by decide +kernel

theorem model50 : packedPow 50 1125899906842653 2 51 (2^50) = 2 := by decide +kernel

theorem model52 : packedPow 52 4503599627370505 2 53 (2^52) = 2 := by decide +kernel

def points2 : List Nat := [70182563184991, 70182563184990, 279917382274317, 279917382274316, 24625101308117, 24625101308116]
def inverse2 : Nat → Nat := invAt [(1,1),(45843890897290,122101116842238),(45843890897291,148715897998834),(212489188707410,209822875465233),(212489188707411,69047745601388),(256118065040856,212672100442521),(256118065040857,211765440049334)]
theorem witness2 : 6 ≤ diffUnif 48 131 := by
  have h : points2.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 48 281474976710701 48 131 203410029972064 points2 inverse2
    (by decide) (by decide) model48 (by decide +kernel)
#print axioms witness2

def points266 : List Nat := [133476181045473, 133476181045472, 335568582827285, 335568582827284, 52242154694134, 52242154694135]
def inverse266 : Nat → Nat := invAt [(1,1),(95549253080342,421139299584525),(95549253080343,577897224519006),(315221428140258,82616850478786),(315221428140259,138333375016919),(361017745223156,906391094880703),(361017745223157,644536678314749)]
theorem witness266 : 6 ≤ diffUnif 50 131 := by
  have h : points266.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 50 1125899906842653 50 131 606597862591070 points266 inverse266
    (by decide) (by decide) model50 (by decide +kernel)
#print axioms witness266

def points516 : List Nat := [241418741156373, 241418741156372, 237738468625052, 237738468625053, 964663627282794, 964663627282795]
def inverse516 : Nat → Nat := invAt [(1,1),(4026040565896,483160690116280),(4026040565897,529693977035412),(1043864088228854,302160280527557),(1043864088228855,275561689376667),(1045407632978814,721715154158766),(1045407632978815,426019936377761)]
theorem witness516 : 6 ≤ diffUnif 50 16779265 := by
  have h : points516.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 50 1125899906842653 50 16779265 760302161780338 points516 inverse516
    (by decide) (by decide) model50 (by decide +kernel)
#print axioms witness516

def points810 : List Nat := [195122004457723, 195122004457722, 1164484879862109, 1164484879862108, 3571561057575737, 3571561057575736]
def inverse810 : Nat → Nat := invAt [(1,1),(1286847940473254,2520577314434487),(1286847940473255,2729568497958322),(2413733498137188,2714431282168505),(2413733498137189,2313080554868186),(3378965626624962,2450833884817993),(3378965626624963,1681259696426690)]
theorem witness810 : 6 ≤ diffUnif 52 11 := by
  have h : points810.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 52 4503599627370505 52 11 2450295032744223 points810 inverse810
    (by decide) (by decide) model52 (by decide +kernel)
#print axioms witness810

end MathFleet.W104.CubicAmbientOrbit485052
