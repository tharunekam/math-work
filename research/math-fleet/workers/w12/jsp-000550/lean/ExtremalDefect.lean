import GeneralDefect
import PeriodicDefect

/-! The global lower and upper defect bounds are attained at explicit starts. -/
namespace JSP550Extreme
open JSP550Defect JSP550General JSP550Periodic Finset

private theorem period_pos (k : ℕ) : 0 < lcmInterval 0 k := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  exact Nat.ne_of_gt (mem_Ioc.mp hi).1

private theorem chosen_clipped (k j : ℕ) (hj : j < k) :
    clippedProduct (lcmInterval 0 k) (lcmInterval 0 k-1) (j+1) =
      lcmInterval 0 k * j.factorial := by
  let T := lcmInterval 0 k
  have ht : 0 < T := period_pos k
  induction j with
  | zero =>
    change T.gcd (T-1+0+1)*1 = T*1
    rw [show T-1+0+1 = T by omega,Nat.gcd_self]
  | succ j ih =>
    have hjk : j+1 ≤ k := by omega
    have hjT : j+1 ∣ T :=
      Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨(by omega : 0<j+1), (by omega : j+1≤0+k)⟩)
    rw [clippedProduct, ih (by omega)]
    change T.gcd (T-1+(j+1)+1)*(T*j.factorial) = T*(j+1).factorial
    rw [show T-1+(j+1)+1 = j+1+T by omega, Nat.gcd_add_self_right, Nat.gcd_eq_right hjT,
      Nat.factorial_succ]
    ring

theorem maximum_defect_attained (k : ℕ) (hk : 0 < k) :
    blockDefect (lcmInterval 0 k-1) k = (k-1).factorial := by
  have hh := chosen_clipped k (k-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at hh
  rw [defect_from_period, hh, Nat.mul_div_cancel_left _ (period_pos k)]

/-- The ratio T/k bounding all normalized defects occurs between two
actual disjoint starts, at every positive length. -/
theorem extreme_ratio_attained (k : ℕ) (hk : 0 < k) :
    ∃ n m : ℕ, n+k ≤ m ∧
      blockDefect m k = (lcmInterval 0 k / k) * blockDefect n k := by
  let T := lcmInterval 0 k
  have hkT : k ∣ T := Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨hk,(by omega : k ≤ 0+k)⟩)
  have ht := period_pos k
  have hkt : k ≤ T := Nat.le_of_dvd ht hkT
  refine ⟨0,T-1+T,by omega,?_⟩
  rw [defect_periodic, maximum_defect_attained k hk]
  have hp : blockProduct 0 k = k.factorial := by
    clear hkt hkT ht T hk
    induction k with
    | zero => rfl
    | succ j ih => simp [blockProduct,Nat.factorial_succ,ih]
  have hfac : k.factorial = k*(k-1).factorial := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [Nat.factorial_succ]
  apply Nat.eq_of_mul_eq_mul_left hk
  calc
    k*(k-1).factorial = blockProduct 0 k := hfac.symm.trans hp.symm
    _ = blockDefect 0 k * T := blockProduct_eq 0 k
    _ = k*((T/k)*blockDefect 0 k) := by
      rw [← mul_assoc, Nat.mul_div_cancel_left' hkT, mul_comm]

#print axioms maximum_defect_attained
#print axioms extreme_ratio_attained
end JSP550Extreme
