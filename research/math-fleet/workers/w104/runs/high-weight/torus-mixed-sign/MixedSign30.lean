import PackedWitness
namespace MathFleet.W104.MixedSign30
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 30 3 2 31 (2^30) = 2 := by decide +kernel

def points0 : List Nat := [371579188, 371579189, 545685958, 545685959, 722627884, 722627885]
def inverse0 : Nat → Nat := invAt [(1,1),(194309354,218126162),(194309355,442890727),(916674802,276397812),(916674803,170951077),(1027060760,587011178),(1027060761,584127196)]
theorem witness0 : 6 ≤ diffUnif 30 119304646 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 119304646 442890727 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

def points1 : List Nat := [125081060, 125081061, 757174620, 757174621, 1040264937, 1040264936]
def inverse1 : Nat → Nat := invAt [(1,1),(320913332,455278298),(320913333,343059043),(710214840,809636537),(710214841,1057784743),(964016908,667134726),(964016909,816563909)]
theorem witness1 : 6 ≤ diffUnif 30 943591298 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 30 3 30 943591298 405208285 points1 inverse1
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness1
end MathFleet.W104.MixedSign30
