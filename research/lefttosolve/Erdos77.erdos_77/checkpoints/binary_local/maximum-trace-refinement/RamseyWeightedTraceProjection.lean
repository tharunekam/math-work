prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC
import RamseyWeightedTraceCutoff

namespace Erdos77WeightedTraces

/-- A width count for a maximum clique of order m is bounded uniformly in
m≤k. The exponents from the trace weight and the face estimate cancel. -/
theorem project_width (k m s q L : Nat) (positive : 0<q) (sm : s≤m) (mk : m≤k)
    (traceBound : q^k * (L*(q*q)^(m-s)) ≤ (q+1)^k * (q*q+q)^m) :
    L * q^(2*(k-s)) ≤ (q+1)^(2*k) := by
  have rightBase : q*q+q = q*(q+1) := by rw [Nat.mul_add, Nat.mul_one]
  have lo : q^k * (L*(q*q)^(m-s)) = (L*q^(k+m-2*s))*q^m := by
    rw [Nat.mul_pow]
    calc
      _ = L*(q^k*q^(m-s)*q^(m-s)) := by ac_rfl
      _ = L*q^(k+(m-s)+(m-s)) := by rw [Nat.pow_add, Nat.pow_add]
      _ = (L*q^(k+m-2*s))*q^m := by
        rw [Nat.mul_assoc,←Nat.pow_add, show k+m-2*s+m=k+(m-s)+(m-s) by omega]
  have hi : (q+1)^k * (q*q+q)^m = (q+1)^(k+m)*q^m := by
    rw [rightBase, Nat.mul_pow, Nat.pow_add]
    ac_rfl
  rw [lo,hi] at traceBound
  have reduced := Nat.le_of_mul_le_mul_right traceBound (Nat.pow_pos positive)
  have extra : q^(k-m) ≤ (q+1)^(k-m) := Nat.pow_le_pow_left (by omega) _
  have pad := Nat.mul_le_mul reduced extra
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add] at pad
  rw [show k+m-2*s+(k-m)=2*(k-s) by omega, show k+m+(k-m)=2*k by omega] at pad
  exact pad

/-- The 24-width large-clique cutoff follows from the graph moment at
q=23, including the case where the trace width is the whole clique. -/
theorem projected_cutoff (k m L : Nat) (hk : 9216≤k) (mk : m≤k)
    (traceBound : 23^k * (L*(23*23)^(m-min m (k/24))) ≤ 24^k*(23*23+23)^m) :
    L ≤ 2^((k-2)/2) := by
  have h := project_width k m (min m (k/24)) 23 L (by decide) (Nat.min_le_left ..) mk traceBound
  apply weighted_cutoff k L hk
  exact Nat.le_trans (Nat.mul_le_mul_left L
    (Nat.pow_le_pow_right (by decide : 0<23) (by have := Nat.min_le_right m (k/24); omega))) h

end Erdos77WeightedTraces

#print axioms Erdos77WeightedTraces.project_width
#print axioms Erdos77WeightedTraces.projected_cutoff
