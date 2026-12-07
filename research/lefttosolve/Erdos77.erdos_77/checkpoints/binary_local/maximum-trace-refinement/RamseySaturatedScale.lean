prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC
import RamseySaturatedThreshold

namespace Erdos77Saturated

theorem rounding_square (n z : Nat) (order : 4≤n) (below : z*z≤n) :
    (z+2)*(z+2)≤4*n := by
  by_cases large : 2≤z
  · have h : z+2≤2*z := by omega
    calc
      _ ≤ (2*z)*(2*z) := Nat.mul_le_mul h h
      _ = 4*(z*z) := by change _=(2*2)*(z*z); ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 4 below
  · have h : z+2≤3 := by omega
    exact (Nat.mul_le_mul h h).trans (by omega)

theorem enough_for_clique (k n L : Nat) (hk : 724≤k) (order : 0<n)
    (firstMoment : 2^((k-2)/2)≤n) (localError : L*L≤4*n) :
    20^k*(k*L)<17^k*n := by
  have e := Nat.lt_of_lt_of_le (exponential_threshold k hk) (Nat.mul_le_mul_right _ firstMoment)
  have amplified := Nat.mul_lt_mul_of_pos_left e order
  have exponent : 2*k=k+k := by omega
  have low : (20^k*(k*L))*(20^k*(k*L))≤n*(4*(k*k)*20^(2*k)) := by
    calc
      _ = (20^k*20^k)*(k*k)*(L*L) := by ac_rfl
      _ ≤ (20^k*20^k)*(k*k)*(4*n) := Nat.mul_le_mul_left _ localError
      _ = _ := by rw [exponent,Nat.pow_add]; ac_rfl
  have high : n*(n*17^(2*k))=(17^k*n)*(17^k*n) := by
    rw [exponent,Nat.pow_add]
    ac_rfl
  have separated := Nat.lt_of_le_of_lt low amplified
  rw [high] at separated
  exact Nat.lt_of_not_ge (fun opposed =>
    (Nat.not_le_of_gt separated) (Nat.mul_le_mul opposed opposed))

end Erdos77Saturated

#print axioms Erdos77Saturated.rounding_square
#print axioms Erdos77Saturated.enough_for_clique
