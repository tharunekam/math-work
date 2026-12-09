import PackedWitness

namespace MathFleet.W104.CubicAmbientOrbit424446
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model42 : packedPow 42 4398046511143 2 43 (2^42) = 2 := by decide +kernel

theorem model44 : packedPow 44 17592186044449 2 45 (2^44) = 2 := by decide +kernel

theorem model46 : packedPow 46 70368744177667 2 47 (2^46) = 2 := by decide +kernel

def points154 : List Nat := [1870269233033, 1870269233032, 2288951557916, 2288951557917, 3455202929478, 3455202929479]
def inverse154 : Nat → Nat := invAt [(1,1),(1307985335386,4389379032033),(1307985335387,3929925784655),(2847808625870,4177634574903),(2847808625871,2251153143111),(4018019453076,3841627974425),(4018019453077,2852272129438)]
theorem witness154 : 6 ≤ diffUnif 42 1049089 := by
  have h : points154.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 42 4398046511143 42 1049089 2074332703987 points154 inverse154
    (by decide) (by decide) model42 (by decide +kernel)
#print axioms witness154

def points330 : List Nat := [9992898299142, 9992898299143, 4700982520630, 4700982520631, 13674886173095, 13674886173094]
def inverse330 : Nat → Nat := invAt [(1,1),(6018484196512,15258493417011),(6018484196513,17042078686640),(8973912586896,16831575891603),(8973912586897,5277814228718),(14638041525808,5713248943985),(14638041525809,12099261684262)]
theorem witness330 : 6 ≤ diffUnif 44 6291457 := by
  have h : points330.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 44 17592186044449 44 6291457 3674135132274 points330 inverse330
    (by decide) (by decide) model44 (by decide +kernel)
#print axioms witness330

def points898 : List Nat := [40448435685925, 40448435685924, 29636458493101, 29636458493100, 47335545251685, 47335545251684]
def inverse898 : Nat → Nat := invAt [(1,1),(17336785972544,8485501005767),(17336785972545,3353921490732),(54947341702088,26207075904403),(54947341702089,61374283720716),(68435542326920,23384557810680),(68435542326921,6711060044884)]
theorem witness898 : 6 ≤ diffUnif 46 16779265 := by
  have h : points898.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 46 70368744177667 46 16779265 64312620717204 points898 inverse898
    (by decide) (by decide) model46 (by decide +kernel)
#print axioms witness898

end MathFleet.W104.CubicAmbientOrbit424446
