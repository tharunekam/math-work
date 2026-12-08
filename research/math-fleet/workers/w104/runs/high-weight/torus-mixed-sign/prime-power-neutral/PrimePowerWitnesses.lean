import PackedWitness

set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

namespace MathFleet.W104.NeutralPrimePower5
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 4 3 2 5 (2^4) = 2 := by decide +kernel

def points0 : List Nat := [0,1,9,8,10,11]
def inverse0 : Nat → Nat := invAt [(1,1),(9,2),(8,15),(10,12),(11,5),(3,14),(2,9)]
theorem witness0 : 6 ≤ diffUnif 4 2 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 4 3 4 2 1 points0 inverse0 (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.NeutralPrimePower5

namespace MathFleet.W104.NeutralPrimePower25
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 20 9 2 21 (2^20) = 2 := by decide +kernel

def points0 : List Nat := [0,1,1044993,1044992,500264,500265]
def inverse0 : Nat → Nat := invAt [(1,1),(1044993,544808),(1044992,241643),(500264,786370),(500265,265667),(544809,241642),(544808,1044993)]
theorem witness0 : 6 ≤ diffUnif 20 11252 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 20 9 20 11252 1 points0 inverse0 (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

def points1 : List Nat := [0,1,1044993,1044992,500264,500265]
def inverse1 : Nat → Nat := invAt [(1,1),(1044993,544808),(1044992,241643),(500264,786370),(500265,265667),(544809,241642),(544808,1044993)]
theorem witness1 : 6 ≤ diffUnif 20 23528 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 20 9 20 23528 1 points1 inverse1 (by decide) (by decide) model (by decide +kernel)
#print axioms witness1

def points2 : List Nat := [377174,377175,365220,365221,829632,829633]
def inverse2 : Nat → Nat := invAt [(1,1),(21490,676994),(21491,789400),(616854,215936),(616855,66896),(604772,358655),(604773,732665)]
theorem witness2 : 6 ≤ diffUnif 20 21482 := by
  have h : (points2).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 20 9 20 21482 555653 points2 inverse2 (by decide) (by decide) model (by decide +kernel)
#print axioms witness2

def points3 : List Nat := [0,1,1044993,1044992,500264,500265]
def inverse3 : Nat → Nat := invAt [(1,1),(1044993,544808),(1044992,241643),(500264,786370),(500265,265667),(544809,241642),(544808,1044993)]
theorem witness3 : 6 ≤ diffUnif 20 8183 := by
  have h : (points3).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 20 9 20 8183 1 points3 inverse3 (by decide) (by decide) model (by decide +kernel)
#print axioms witness3

def points4 : List Nat := [0,1,1044993,1044992,500264,500265]
def inverse4 : Nat → Nat := invAt [(1,1),(1044993,544808),(1044992,241643),(500264,786370),(500265,265667),(544809,241642),(544808,1044993)]
theorem witness4 : 6 ≤ diffUnif 20 6137 := by
  have h : (points4).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 20 9 20 6137 1 points4 inverse4 (by decide) (by decide) model (by decide +kernel)
#print axioms witness4
end MathFleet.W104.NeutralPrimePower25

namespace MathFleet.W104.NeutralPrimePower13
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 12 9 2 13 (2^12) = 2 := by decide +kernel

def points0 : List Nat := [2506,2507,1234,1235,269,268]
def inverse0 : Nat → Nat := invAt [(1,1),(3352,3179),(3353,2856),(2247,2280),(2246,1609),(1503,3387),(1502,609)]
theorem witness0 : 6 ≤ diffUnif 12 629 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 12 9 12 629 1186 points0 inverse0 (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.NeutralPrimePower13

namespace MathFleet.W104.NeutralPrimePower17
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 8 135 2 9 (2^8) = 2 := by decide +kernel

def points0 : List Nat := [107,106,252,253,83,82]
def inverse0 : Nat → Nat := invAt [(1,1),(151,112),(150,211),(56,169),(57,99),(175,76),(174,82)]
theorem witness0 : 6 ≤ diffUnif 8 104 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 8 135 8 104 108 points0 inverse0 (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

def points1 : List Nat := [240,241,188,189,76,77]
def inverse1 : Nat → Nat := invAt [(1,1),(76,175),(77,83),(188,158),(189,237),(240,144),(241,47)]
theorem witness1 : 6 ≤ diffUnif 8 224 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 8 135 8 224 119 points1 inverse1 (by decide) (by decide) model (by decide +kernel)
#print axioms witness1

def points2 : List Nat := [116,117,182,183,45,44]
def inverse2 : Nat → Nat := invAt [(1,1),(194,131),(195,2),(89,48),(88,214),(155,17),(154,234)]
theorem witness2 : 6 ≤ diffUnif 8 89 := by
  have h : (points2).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 8 135 8 89 170 points2 inverse2 (by decide) (by decide) model (by decide +kernel)
#print axioms witness2

def points3 : List Nat := [24,25,221,220,145,144]
def inverse3 : Nat → Nat := invAt [(1,1),(197,208),(196,84),(137,248),(136,224),(76,175),(77,83)]
theorem witness3 : 6 ≤ diffUnif 8 209 := by
  have h : (points3).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 8 135 8 209 198 points3 inverse3 (by decide) (by decide) model (by decide +kernel)
#print axioms witness3

def points4 : List Nat := [155,154,39,38,107,106]
def inverse4 : Nat → Nat := invAt [(1,1),(188,158),(189,237),(240,144),(241,47),(76,175),(77,83)]
theorem witness4 : 6 ≤ diffUnif 8 74 := by
  have h : (points4).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 8 135 8 74 169 points4 inverse4 (by decide) (by decide) model (by decide +kernel)
#print axioms witness4

def points5 : List Nat := [178,179,97,96,145,144]
def inverse5 : Nat → Nat := invAt [(1,1),(211,150),(210,113),(35,251),(34,142),(240,144),(241,47)]
theorem witness5 : 6 ≤ diffUnif 8 194 := by
  have h : (points5).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 8 135 8 194 109 points5 inverse5 (by decide) (by decide) model (by decide +kernel)
#print axioms witness5

def points6 : List Nat := [107,106,252,253,83,82]
def inverse6 : Nat → Nat := invAt [(1,1),(151,112),(150,211),(56,169),(57,99),(175,76),(174,82)]
theorem witness6 : 6 ≤ diffUnif 8 59 := by
  have h : (points6).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 8 135 8 59 178 points6 inverse6 (by decide) (by decide) model (by decide +kernel)
#print axioms witness6
end MathFleet.W104.NeutralPrimePower17

namespace MathFleet.W104.NeutralPrimePower29
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 28 3 2 29 (2^28) = 2 := by decide +kernel

def points0 : List Nat := [97437986,97437987,59425585,59425584,36948067,36948066]
def inverse0 : Nat → Nat := invAt [(1,1),(105122323,105002138),(105122322,98462397),(134021441,131825214),(134021440,49174313),(28904274,43208009),(28904275,123957481)]
theorem witness0 : 6 ≤ diffUnif 28 131063 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 28 3 28 131063 2896236 points0 inverse0 (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.NeutralPrimePower29

namespace MathFleet.W104.NeutralPrimePower37
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 36 513 2 37 (2^36) = 2 := by decide +kernel

def points0 : List Nat := [44687486772,44687486773,50733499852,50733499853,58996396327,58996396326]
def inverse0 : Nat → Nat := invAt [(1,1),(7120300792,54286951678),(7120300793,16951836392),(33753759251,22879589656),(33753759250,68220704848),(27707987179,63234739466),(27707987178,64996554873)]
theorem witness0 : 6 ≤ diffUnif 36 3932144 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 36 513 36 3932144 28481513613 points0 inverse0 (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.NeutralPrimePower37

namespace MathFleet.W104.NeutralPrimePower41
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 20 9 2 21 (2^20) = 2 := by decide +kernel

def points0 : List Nat := [913444,913445,991439,991438,722607,722606]
def inverse0 : Nat → Nat := invAt [(1,1),(184555,371941),(184554,204885),(456331,622794),(456330,172912),(271968,492673),(271969,777213)]
theorem witness0 : 6 ≤ diffUnif 20 36827 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 20 9 20 36827 861877 points0 inverse0 (by decide) (by decide) model (by decide +kernel)
#print axioms witness0
end MathFleet.W104.NeutralPrimePower41

namespace MathFleet.W104.NeutralPrimePower43
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat := ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 14 33 2 15 (2^14) = 2 := by decide +kernel

def points0 : List Nat := [12074,12075,12361,12360,8034,8035]
def inverse0 : Nat → Nat := invAt [(1,1),(8035,13224),(8034,11336),(12360,14331),(12361,931),(12075,9044),(12074,5516)]
theorem witness0 : 6 ≤ diffUnif 14 5206 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 5206 11840 points0 inverse0 (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

def points1 : List Nat := [258,259,8076,8077,9777,9776]
def inverse1 : Nat → Nat := invAt [(1,1),(7822,6377),(7823,6708),(10035,9301),(10034,15946),(14781,13478),(14780,9328)]
theorem witness1 : 6 ≤ diffUnif 14 1777 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 1777 15839 points1 inverse1 (by decide) (by decide) model (by decide +kernel)
#print axioms witness1

def points2 : List Nat := [10175,10174,12051,12050,6844,6845]
def inverse2 : Nat → Nat := invAt [(1,1),(2220,15026),(2221,10391),(15619,825),(15618,12728),(13743,2992),(13742,5733)]
theorem witness2 : 6 ≤ diffUnif 14 4317 := by
  have h : (points2).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 14 33 14 4317 5106 points2 inverse2 (by decide) (by decide) model (by decide +kernel)
#print axioms witness2
end MathFleet.W104.NeutralPrimePower43
