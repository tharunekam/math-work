import PackedWitness

namespace MathFleet.W104.DescentSteps
open MathFleet.W23.A401119

theorem packed_step (w red x k d p sq out : Nat)
    (prev : packedPow w red x k (d/2) = p)
    (hsq : packedMul w red p p = sq)
    (hbit : (if d%2=1 then packedMul w red sq x else sq) = out) :
    packedPow w red x (k+1) d = out := by
  change (if d%2=1 then
    packedMul w red (packedMul w red (packedPow w red x k (d/2)) (packedPow w red x k (d/2))) x
    else packedMul w red (packedPow w red x k (d/2)) (packedPow w red x k (d/2))) = out
  rw [prev,hsq]
  exact hbit

#print axioms packed_step
end MathFleet.W104.DescentSteps
