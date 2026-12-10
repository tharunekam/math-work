import Mathlib

namespace W57.PeriodicMotif

/-- Exact scalar cancellation of the regular ring's linear contribution.
The error E includes the (unformalized here) periodic disk discrepancy. -/
theorem shell_upper (n m R b delta k e D E q : ℝ)
    (hk : 0 ≤ k)
    (hn : n ≤ m + 4*k*(R-b+e)^2 + E + q)
    (hm : m ≤ 8*k*delta*R)
    (hD : 4*R^2 ≤ D^2+1)
    (hb : 8*k*(delta-b)*R ≤ k)
    (he : 8*k*R*e ≤ 4*k*D*e+k)
    (hsq : 4*k*(b-e)^2 ≤ 3*k) :
    n ≤ k*D^2+4*k*D*e+E+q+6*k := by
  have hd := mul_le_mul_of_nonneg_left hD hk
  have hident : 8*k*delta*R+4*k*(R-b+e)^2 =
      4*k*R^2+8*k*(delta-b)*R+8*k*R*e+4*k*(b-e)^2 := by ring
  linarith only [hn, hm, hd, hb, he, hsq, hident]

/-- Combining the actual global comparison with a periodic-core upper bound. -/
theorem shell_obstruction (n k D e E q gamma : ℝ)
    (hl : 1+k*D^2+gamma*D ≤ n)
    (hu : n ≤ k*D^2+4*k*D*e+E+q+6*k) :
    1+gamma*D ≤ q+4*k*D*e+E+6*k := by
  linarith only [hl, hu]

/-- Bounding the determinant of the rounded period vectors by the
area budget of an anisotropic rectangular period. -/
theorem rectangular_determinant (w h c a b d z : ℝ)
    (hw : 0 ≤ w) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (ha : |a| ≤ w+3*c+4) (hz : |z| ≤ h+3*c+4)
    (hb : |b| ≤ c) (hd : |d| ≤ c) :
    |a*z-b*d| ≤ (w+3*c+4)*(h+3*c+4)+c^2 := by
  have h1 := mul_le_mul ha hz (abs_nonneg z)
    (by linarith : 0 ≤ w+3*c+4)
  have h2 := mul_le_mul hb hd (abs_nonneg d) hc
  calc
    |a*z-b*d| = |a*z+ -(b*d)| := by rw [sub_eq_add_neg]
    _ ≤ |a * z| + |-(b * d)| := abs_add_le _ _
    _ = |a| * |z| + |b| * |d| := by rw [abs_neg, abs_mul, abs_mul]
    _ ≤ (w+3*c+4)*(h+3*c+4)+c^2 := by nlinarith only [h1,h2]

/-- The rectangular density bound cannot pay for a positive integer
gain when its area-times-shear product is sufficiently small. -/
theorem no_strip_gain (q b : ℕ) (eta A delta : ℝ)
    (hd : 1/3 < delta)
    (hcap : (q:ℝ)-(b:ℝ) ≤ A*2*eta/(3*delta))
    (hsmall : A*eta ≤ 1/2) :
    q ≤ b := by
  by_contra! h
  have hb : b+1 ≤ q := by omega
  have hb' : (b:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast hb
  have hx : (q:ℝ)-(b:ℝ) ≥ 1 := by linarith only [hb']
  have hy : (1:ℝ) ≤ A*2*eta/(3*delta) := le_trans hx hcap
  have hz := (le_div_iff₀ (by linarith : 0 < 3*delta)).1 hy
  nlinarith only [hd,hz,hsmall]

#print axioms shell_upper
#print axioms shell_obstruction
#print axioms rectangular_determinant
#print axioms no_strip_gain

end W57.PeriodicMotif
