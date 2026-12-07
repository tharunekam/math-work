import ThirtyStarSplit
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Erdos132.ThirtyStarSieve

noncomputable def standard : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/30)

theorem standard_root : IsPrimitiveRoot standard 30 := Complex.isPrimitiveRoot_exp _ (by decide)

private noncomputable def theta (k : ℕ) : ℝ := 2*Real.pi*k/30

private theorem standard_coordinates (k : ℕ) :
    (standard^k).re=Real.cos (theta k) ∧ (standard^k).im=Real.sin (theta k) := by
  unfold standard
  rw [← Complex.exp_nat_mul]
  have e : (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I/30) = (theta k:ℂ)*Complex.I := by
    unfold theta
    push_cast
    ring
  rw [e]
  simp [Complex.exp_re,Complex.exp_im]

private theorem short_fold (j : ℕ) (small : j<30)
    (re : (1/2:ℝ)<Real.cos (theta j)) : j<5 ∨ 25<j := by
  have folded {k : ℕ} (a : 5≤k) (b : k≤15) : Real.cos (theta k)≤1/2 := by
    have pa : (5:ℝ)≤k := by exact_mod_cast a
    have pb : (k:ℝ)≤15 := by exact_mod_cast b
    have low : Real.pi/3 ≤ theta k := by
      unfold theta; nlinarith [mul_le_mul_of_nonneg_left pa Real.pi_pos.le]
    have high : theta k≤Real.pi := by
      unfold theta; nlinarith [mul_le_mul_of_nonneg_left pb Real.pi_pos.le]
    simpa using Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) high low
  by_contra! h
  by_cases low : j≤15
  · exact (not_lt_of_ge (folded h.1 low)) re
  · have e : theta j=2*Real.pi-theta (30-j) := by
      unfold theta
      rw [Nat.cast_sub (by omega : j≤30)]
      push_cast
      ring
    have c : Real.cos (theta j) = Real.cos (theta (30-j)) := by
      rw [e,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,one_mul,zero_mul,add_zero]
    rw [c] at re
    exact (not_lt_of_ge (folded (by omega : 5≤30-j) (by omega))) re

/-- The integral exponent and its sign agree with the actual oriented side of
the real axis. This covers all eight permitted signed angles, without a
finite sampling of real trigonometric values. -/
theorem signed_chart {x : ℂ} (root : x^30=1) (re : (1/2:ℝ)<x.re) (nontrivial : x≠1) :
    ∃ k : ℤ, k∈signed ∧ standard^k=x ∧ (0<k ↔ 0<x.im) := by
  obtain ⟨j,limit,power⟩ := standard_root.eq_pow_of_pow_eq_one root
  have coordinates := standard_coordinates j
  rw [power] at coordinates
  have pos : 0<j := by
    by_contra! z
    have e : j=0 := by omega
    exact nontrivial (by simpa [e] using power.symm)
  have P := Real.pi_pos
  rcases short_fold j limit (by simpa only [←coordinates.1] using re) with low|high
  · refine ⟨(j:ℤ),?_,by simpa using power,?_⟩
    · interval_cases j <;> decide +kernel
    · have jr : (0:ℝ)<j := by exact_mod_cast pos
      have jh : (j:ℝ)<5 := by exact_mod_cast low
      have anglePos : 0<theta j := by unfold theta; positivity
      have angleSmall : theta j<Real.pi := by
        unfold theta; nlinarith [mul_lt_mul_of_pos_left jh P]
      have up := Real.sin_pos_of_pos_of_lt_pi anglePos angleSmall
      rw [← coordinates.2] at up
      exact iff_of_true (by exact_mod_cast pos) up
  · refine ⟨(j:ℤ)-30,?_,?_,?_⟩
    · interval_cases j <;> decide +kernel
    · have nz : standard≠0 := standard_root.ne_zero (by decide)
      rw [zpow_sub₀ nz,zpow_natCast,show standard^(30:ℤ)=1 by exact_mod_cast standard_root.pow_eq_one,
        div_one,power]
    · have coset : theta j=2*Real.pi-theta (30-j) := by
        unfold theta
        rw [Nat.cast_sub (by omega : j≤30)]
        push_cast
        ring
      have opp : Real.sin (theta j) = -Real.sin (theta (30-j)) := by
        rw [coset,Real.sin_sub,Real.cos_two_pi,Real.sin_two_pi,zero_mul,one_mul,zero_sub]
      have pos' : (0:ℝ)<(30-j:ℕ) := by exact_mod_cast (by omega : 0<30-j)
      have top : ((30-j:ℕ):ℝ)<5 := by exact_mod_cast (by omega : 30-j<5)
      have ap : 0<theta (30-j) := by unfold theta; positivity
      have al : theta (30-j)<Real.pi := by
        unfold theta; nlinarith [mul_lt_mul_of_pos_left top P]
      have down := Real.sin_pos_of_pos_of_lt_pi ap al
      exact iff_of_false (by omega) (by rw [coordinates.2,opp]; linarith)

end Erdos132.ThirtyStarSieve

#print axioms Erdos132.ThirtyStarSieve.signed_chart
