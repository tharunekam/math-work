import PackedWitness

namespace MathFleet.W104.CubicReciprocalTorsion
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

-- Exact algebraic cores, and concrete canonical witness. Staged, not compiled.
theorem reciprocal_identity {F : Type*} [Field F] (v V W : F)
    (htwo : (2 : F) = 0) :
    v * (V+1) * (W+1) + (v+1)*V*W = v+v*(V+W)+V*W := by
  linear_combination (v*V*W) * htwo

theorem shifted_derivative {F : Type*} [Field F] (v V W t : F)
    (htwo : (2 : F) = 0) (ht : t^2+t=1) :
    (v+t)*(V+t+1)*(W+t+1)+(v+t+1)*(V+t)*(W+t) =
      1+v+v*(V+W)+V*W := by
  linear_combination ht +
    (t^3+(V+W+v+1)*t^2+(V*W+V*v+V+W*v+W+v)*t+V*W*v)*htwo

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model58 : packedPow 58 288230376151711843 2 59 (2^58) = 2 := by decide +kernel

def points58 : List Nat := [0,1,151888728628218818,151888728628218819,243175750048040284,163890303459576796]
def inverse58 : Nat → Nat := invAt [(1,1),(26419763938033694,132243247690099664),(26419763938033695,24249315872743683),(79286138624052864,24783136594618984),(91324267922132638,22774884585039044),(91324267922132639,2504149213744812),(151888728628218818,151888728628218819),(151888728628218819,151888728628218818),(163890303459576796,26594805592596803),(163890303459576797,134439444953625005),(243175750048040284,211229434535054283),(243175750048040285,195434400840241178)]

theorem witness58 : 6 ≤ diffUnif 58 549764202497 := by
  have h : points58.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 58 288230376151711843 58 549764202497 1 points58 inverse58
    (by decide) (by decide) model58 (by decide +kernel)

#print axioms reciprocal_identity
#print axioms shifted_derivative
#print axioms witness58
end MathFleet.W104.CubicReciprocalTorsion
