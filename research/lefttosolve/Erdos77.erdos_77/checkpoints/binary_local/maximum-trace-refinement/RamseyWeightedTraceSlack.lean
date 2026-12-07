prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77WeightedTraces

set_option exponentiation.threshold 13000 in
set_option maxRecDepth 24000 in
theorem tilted_power_slack (k L : Nat) (bound : L*23^(2*(k-k/24)) ≤ 24^(2*k)) :
    L^6144 ≤ 2^(3071*k) := by
  have block : 24^12288 ≤ 2^3071*23^11776 := by decide
  have amplified := Nat.pow_le_pow_left bound 6144
  rw [Nat.mul_pow,←Nat.pow_mul 23,←Nat.pow_mul 24] at amplified
  have comparison := Nat.pow_le_pow_left block k
  rw [←Nat.pow_mul 24,Nat.mul_pow,←Nat.pow_mul 2,←Nat.pow_mul 23] at comparison
  rw [show (2*k)*6144=12288*k by omega] at amplified
  have den : 23^(11776*k) ≤ 23^((2*(k-k/24))*6144) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left (L^6144) den) (Nat.le_trans amplified comparison)) (Nat.pow_pos (by decide))

private theorem linear_room (n : Nat) : 12288*(19+n+1) ≤ 2^(19+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 19+(n+1)=(19+n)+1 by omega, Nat.pow_succ]
    omega

set_option exponentiation.threshold 13000 in
/-- For every k≥2^18 the gap below the first-moment exponent absorbs
the small-trace count and the clique itself, even after multiplying
both counts by one plus the trace width. -/
theorem absorb_small_traces (k L : Nat) (big : 262144≤k)
    (bound : L*23^(2*(k-k/24)) ≤ 24^(2*k)) :
    (k/24+1)*(L+k) ≤ 2^((k-2)/2) := by
  let u := k/12288
  let d := (k-2)/2
  have finalRoom : d-2+1≤d := by dsimp [d]; omega
  have linear := linear_room (u-19)
  rw [show 19+(u-19)=u by dsimp [u]; omega] at linear
  have kpow : k+1 ≤ 2^u := Nat.le_trans (show k+1 ≤ 12288*(u+1) by dsimp [u]; omega) linear
  have width : k/24+1 ≤ 2^u := Nat.le_trans (show k/24+1 ≤ k+1 by omega) kpow
  have spare : 2*u+2≤d := by dsimp [u,d]; omega
  have slack : 3071*k ≤ (d-u-2)*6144 := by dsimp [u,d]; omega
  have power := Nat.le_trans (tilted_power_slack k L bound) (Nat.pow_le_pow_right (by decide) slack)
  rw [Nat.pow_mul] at power
  have small : L≤2^(d-u-2) := by
    apply Nat.le_of_not_lt
    intro bad
    exact (Nat.not_lt_of_ge power) (Nat.pow_lt_pow_left bad (by decide : 6144≠0))
  have first := Nat.mul_le_mul width small
  rw [←Nat.pow_add,show u+(d-u-2)=d-2 by omega] at first
  have second := Nat.mul_le_mul width (Nat.le_trans (show k≤k+1 by omega) kpow)
  rw [←Nat.pow_add] at second
  have second' := Nat.le_trans second (Nat.pow_le_pow_right (by decide : 0<2) (by omega : u+u≤d-2))
  have total := Nat.add_le_add first second'
  rw [←Nat.mul_add] at total
  have doubling : 2^(d-2)+2^(d-2)=2^((d-2)+1) := by rw [Nat.pow_succ,Nat.mul_two]
  rw [doubling] at total
  exact Nat.le_trans total (Nat.pow_le_pow_right (by decide : 0<2) finalRoom)

/-- If only large traces can consume more than the slack, their incidence
already forces the exact multiplier 24 for one neighborhood. -/
theorem degree_from_width (k m L H D : Nat) (mk : m<k)
    (small : (k/24+1)*(L+k) ≤ D) (large : H*(k/24+1) ≤ m*D) :
    m+L+H ≤ 24*D := by
  let b := k/24+1
  have room : m+1 ≤ 24*b := by dsimp [b]; omega
  have before : (m+L)*b ≤ D := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left b (by omega : m+L≤L+k)) small
  have sum := Nat.add_le_add before large
  rw [←Nat.add_mul] at sum
  have upper : D+m*D = (m+1)*D := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [upper] at sum
  have result := Nat.le_trans sum (Nat.mul_le_mul_right D room)
  rw [show 24*b*D=24*D*b by ac_rfl] at result
  exact Nat.le_of_mul_le_mul_right result (by dsimp [b]; omega)

end Erdos77WeightedTraces

#print axioms Erdos77WeightedTraces.tilted_power_slack
#print axioms Erdos77WeightedTraces.absorb_small_traces
#print axioms Erdos77WeightedTraces.degree_from_width
