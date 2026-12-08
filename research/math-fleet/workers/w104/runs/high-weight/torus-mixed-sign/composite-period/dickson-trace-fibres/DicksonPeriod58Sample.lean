import PackedWitness
namespace MathFleet.W104.DicksonPeriod58Sample
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 58 524289 2 59 (2^58) = 2 := by decide +kernel

def points0 : List Nat := [10400099249097112, 10400099249097113, 100130568273577536, 100130568273577537, 213411973535933126, 213411973535933127]
def inverse0 : Nat → Nat := invAt [(1,1),(92129098880896984,182451334247647439),(92129098880896985,214356034136347445),(203440278083971934,60409894252500627),(203440278083971935,99510346494366353),(258267823161631878,204154162345400780),(258267823161631879,178331031264324810)]
theorem witness0 : 6 ≤ diffUnif 58 29527900112 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 58 524289 58 29527900112 31344268509184655 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

def points1 : List Nat := [63334843651038328, 63334843651038329, 158388313157998495, 158388313157998494, 119125914715779865, 119125914715779864]
def inverse1 : Nat → Nat := invAt [(1,1),(91825537761472352,1514808749011136),(91825537761472353,155383649319868758),(203708583276350438,56663561517337884),(203708583276350439,282845305375745333),(258267823161631878,204154162345400780),(258267823161631879,178331031264324810)]
theorem witness1 : 6 ≤ diffUnif 58 1227133511 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 58 524289 58 1227133511 253399471000575072 points1 inverse1
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness1
end MathFleet.W104.DicksonPeriod58Sample
