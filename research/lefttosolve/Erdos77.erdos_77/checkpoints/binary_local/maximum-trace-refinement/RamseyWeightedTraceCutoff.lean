prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erdos77WeightedTraces

set_option exponentiation.threshold 13000 in
set_option maxRecDepth 24000 in
/-- Exact endpoint for the Bernoulli-weighted trace estimate. Writing
s=floor(k/24), the hypothesis is the weighted cover at q=23. The
unweighted mask count at this width has entropy above the threshold. -/
theorem weighted_cutoff (k L : Nat) (hk : 9216≤k)
    (bound : L * 23^(2*(k-k/24)) ≤ 24^(2*k)) :
    L ≤ 2^((k-2)/2) := by
  have block : 24^12288 ≤ 2^3071 * 23^11776 := by decide
  have amplified := Nat.pow_le_pow_left bound 6144
  rw [Nat.mul_pow,←Nat.pow_mul 23,←Nat.pow_mul 24] at amplified
  have comparison := Nat.pow_le_pow_left block k
  rw [←Nat.pow_mul 24,Nat.mul_pow,←Nat.pow_mul 2,←Nat.pow_mul 23] at comparison
  rw [show (2*k)*6144=12288*k by omega] at amplified
  have den : 23^(11776*k) ≤ 23^((2*(k-k/24))*6144) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have pair := Nat.le_trans (Nat.mul_le_mul_left (L^6144) den) (Nat.le_trans amplified comparison)
  have cancel := Nat.le_of_mul_le_mul_right pair (Nat.pow_pos (by decide))
  have slack : 3071*k ≤ ((k-2)/2)*6144 := by omega
  have raised := Nat.le_trans cancel (Nat.pow_le_pow_right (by decide : 0<2) slack)
  rw [Nat.pow_mul] at raised
  apply Nat.le_of_not_lt
  intro bad
  exact (Nat.not_lt_of_ge raised) (Nat.pow_lt_pow_left bad (by decide : 6144≠0))

end Erdos77WeightedTraces

#print axioms Erdos77WeightedTraces.weighted_cutoff
