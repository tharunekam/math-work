import ResidualFixedInterval
import ResidualSixTerminal4d7f

/-! Uniform head bounds for a whole tail of dyadic scales. -/
namespace ResidualEffectiveBound

theorem strict_limit_six4d7f {C R t : Nat} {ps : List Nat} (hc : 0 < C)
    (bal : C*(t+1)*numerator ps = R*t*denominator ps) : C < R := by
  apply Nat.lt_of_not_ge
  intro rev
  have hi := Nat.mul_le_mul (Nat.mul_le_mul_right t rev) (denominator_le ps)
  have lo := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self t) hc)
    (numerator_pos ps)
  rw [← bal] at hi
  exact (Nat.not_lt_of_ge hi) lo

theorem interval_gap_six4d7f {C R t : Nat} (cr : C ≤ R) :
    R*t - C*(t+1) = t*(R-C)-C := by
  have decomp : R*t = C*t + (R-C)*t := by rw [← Nat.add_mul]; congr 1; omega
  rw [decomp, Nat.mul_add, Nat.mul_one, Nat.mul_comm (R-C) t]
  omega

theorem uniform_head_six4d7f {C R t M p : Nat} {ps : List Nat}
    (hc : 0 < C) (hm : 0 < M) (mt : M ≤ t) (pMem : p ∈ ps)
    (least : ∀ q ∈ ps, p ≤ q)
    (bal : C*(t+1)*numerator ps = R*t*denominator ps) :
    (M*(R-C)-C)*(p+1) ≤ M*(ps.length*R) := by
  have cr := Nat.le_of_lt (strict_limit_six4d7f hc bal)
  have hi := (least_factor_interval pMem least bal).2
  have swap : t*(M*(R-C)-C) ≤ M*(t*(R-C)-C) := by
    rw [Nat.mul_sub t (M*(R-C)) C, Nat.mul_sub M (t*(R-C)) C]
    have eqn : t*(M*(R-C)) = M*(t*(R-C)) := by ac_rfl
    rw [eqn]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right C mt) _
  refine Nat.le_of_mul_le_mul_left (c := t) ?_ (by omega)
  calc
    t*((M*(R-C)-C)*(p+1)) = (t*(M*(R-C)-C))*(p+1) := by ac_rfl
    _ ≤ (M*(t*(R-C)-C))*(p+1) := Nat.mul_le_mul_right (p+1) swap
    _ = M*((R*t-C*(t+1))*(p+1)) := by rw [interval_gap_six4d7f cr]; ac_rfl
    _ ≤ M*(ps.length*(R*t)) := Nat.mul_le_mul_left M hi
    _ = t*(M*(ps.length*R)) := by ac_rfl

end ResidualEffectiveBound
#print axioms ResidualEffectiveBound.uniform_head_six4d7f
