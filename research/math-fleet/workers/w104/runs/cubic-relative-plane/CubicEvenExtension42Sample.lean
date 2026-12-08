import PackedWitness
namespace MathFleet.W104.CubicEvenExtension42Sample
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 42 129 2 43 (2^42) = 2 := by decide +kernel

def points1 : List Nat := [34630287488, 34630287489, 38959073424, 38959073425, 588714885248, 588714885249, 584386103440, 584386103441, 588714623104, 588714623105, 584386365584, 584386365585, 34630549632, 34630549633, 38958811280, 38958811281]
def inverse1 : Nat → Nat := invAt [(1,1),(262144,277042167816),(262145,1526782811898),(4328523792,2147483656),(4328523793,4209891146384),(4328785936,1032),(4328785937,1047355478186),(549755815952,274894685192),(549755815953,3113613131474),(549756078096,274894684160),(549756078097,2985447744744),(554084335616,2147484672),(554084335617,3327942549674),(554084597760,277042168832),(554084597761,1244242235088)]
theorem witness1 : 16 ≤ diffUnif 42 521 := by
  have h : (points1).toFinset.card = 16 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 42 129 42 521 2113536 points1 inverse1
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness1

def points2 : List Nat := [268435585, 268435584, 1650140381347, 1650140381346, 1168537288881, 1168537288880]
def inverse2 : Nat → Nat := invAt [(1,1),(619117543442,3532564410173),(619117543443,4092832070187),(1168268853296,330245245887),(1168268853297,3194022957574),(1649871945762,2948649788627),(1649871945763,2270495126118)]
theorem witness2 : 6 ≤ diffUnif 42 194155604137 := by
  have h : (points2).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 42 129 42 194155604137 34361851904 points2 inverse2
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness2
end MathFleet.W104.CubicEvenExtension42Sample
