import RegularPathRigidity

namespace Erdos132.RegularPathRigidity

theorem inverted_step {z : ℂ} {m k : ℕ} (unit : ‖z‖=1) (period : z^m=1) (hk : k≤m) :
    ‖z^(m-k)-1‖=‖z^k-1‖ := by
  have algebra : (z^(m-k)-1)*z^k=1-z^k := by
    rw [sub_mul,one_mul,←pow_add,Nat.sub_add_cancel hk,period]
  have e := congrArg norm algebra
  rw [norm_mul,norm_pow,unit,one_pow,mul_one,norm_sub_rev (1:ℂ) (z^k)] at e
  exact e

theorem step_distance {z : ℂ} {m i j : ℕ} (unit : ‖z‖=1) (period : z^m=1)
    (ij : i≤j) (bound : j≤m) :
    ‖z^i-z^j‖=‖z^min (j-i) (m-(j-i))-1‖ := by
  have algebra : z^j-z^i=(z^(j-i)-1)*z^i := by
    rw [sub_mul,one_mul,←pow_add,Nat.sub_add_cancel ij]
  have e : ‖z^i-z^j‖=‖z^(j-i)-1‖ := by
    rw [norm_sub_rev,algebra,norm_mul,norm_pow,unit,one_pow,mul_one]
  rcases le_total (j-i) (m-(j-i)) with direct | reverse
  · simpa only [min_eq_left direct] using e
  · rw [min_eq_right reverse]
    exact e.trans (inverted_step unit period (by omega : j-i≤m)).symm

theorem unit_chord_one_iff {u : ℂ} (hu : ‖u‖=1) :
    ‖u-1‖=1 ↔ u^2-u+1=0 := by
  have n := (Complex.normSq_apply u).symm.trans (Complex.normSq_eq_norm_sq u)
  rw [hu] at n
  have e := (Complex.normSq_apply (u-1)).symm.trans (Complex.normSq_eq_norm_sq (u-1))
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero] at e
  constructor
  · intro chord
    rw [chord] at e
    have realPart : u.re=1/2 := by nlinarith only [n,e]
    apply Complex.ext
    · simp only [pow_two,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.one_re,Complex.zero_re]
      nlinarith [realPart,n]
    · simp only [pow_two,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.one_im,Complex.zero_im]
      rw [realPart]
      ring
  · intro poly
    have re := congrArg Complex.re poly
    simp only [pow_two,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.one_re,Complex.zero_re] at re
    have im := congrArg Complex.im poly
    simp only [pow_two,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.one_im,Complex.zero_im] at im
    have nonreal : u.im≠0 := by
      intro zero
      rw [zero] at re n
      nlinarith [sq_nonneg (u.re-1/2)]
    have root : (2*u.re-1)*u.im=0 := by linear_combination im
    have realPart : 2*u.re-1=0 := (mul_eq_zero.mp root).resolve_right nonreal
    nlinarith [norm_nonneg (u-1),n,e,realPart]

theorem unit_chord_one_sixth {u : ℂ} (hu : ‖u‖=1) (chord : ‖u-1‖=1) :
    u^6=1 := by
  have poly := (unit_chord_one_iff hu).mp chord
  have h : u^3 = -1 := by linear_combination (u+1)*poly
  calc u^6 = (u^3)^2 := by ring
    _ = 1 := by rw [h]; norm_num

end Erdos132.RegularPathRigidity
#print axioms Erdos132.RegularPathRigidity.inverted_step
#print axioms Erdos132.RegularPathRigidity.step_distance
#print axioms Erdos132.RegularPathRigidity.unit_chord_one_iff
#print axioms Erdos132.RegularPathRigidity.unit_chord_one_sixth
