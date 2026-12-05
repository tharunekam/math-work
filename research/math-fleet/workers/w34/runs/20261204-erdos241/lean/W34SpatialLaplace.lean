import Mathlib

/-! The algebraic and holomorphic consequences of the spatial Laplace identity. -/

namespace W34SpatialLaplace

theorem centered_wronskian (z m dm p dp c : ℂ)
    (h : m*dp - 3*dm*p - 2*m*p = -(c/z^2)) :
    (Complex.exp (z/2)*m) * (Complex.exp (-(z/2))*(dp-p/2)) -
      3*(Complex.exp (z/2)*(dm+m/2)) * (Complex.exp (-(z/2))*p) = -(c/z^2) := by
  have he : Complex.exp (z/2)*Complex.exp (-(z/2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc
    _ = (Complex.exp (z/2)*Complex.exp (-(z/2)))*(m*dp-3*dm*p-2*m*p) := by ring
    _ = _ := by rw [he,one_mul,h]

theorem simple_zero {A U : ℂ → ℂ} {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0)
    (ha : A z = 0)
    (h : A z * deriv U z - 3 * deriv A z * U z = -(c/z^2)) :
    deriv A z ≠ 0 ∧ U z ≠ 0 := by
  have hr : -(c/z^2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hc (pow_ne_zero _ hz))
  constructor
  · intro hd
    apply hr
    rw [← h,ha,hd]
    ring
  · intro hu
    apply hr
    rw [← h,ha,hu]
    ring

theorem ratio_derivative {A U : ℂ → ℂ} {a' u' c z : ℂ}
    (ha : HasDerivAt A a' z) (hu : HasDerivAt U u' z) (hn : A z ≠ 0)
    (wr : A z*u' - 3*a'*U z = -(c/z^2)) :
    HasDerivAt (fun x => U x/(A x)^3) (-(c/z^2)/(A z)^4) z := by
  convert hu.div (ha.pow 3) (pow_ne_zero 3 hn) using 1
  rw [← wr]
  field_simp [hn]
  ring

end W34SpatialLaplace
