import Mathlib

namespace Erdos552

theorem shifted_energy_trace_ring (x t d : ℝ) :
    (x+t)*(x^2+2*t*x-d) =
      x^3+3*t*x^2+(2*t^2-d)*x-t*d := by
  ring

theorem shifted_energy_complete_square (beta alpha rho kappa t : ℝ) :
    beta-2*alpha+4*t^2-4*t*(1-rho)-kappa =
      (rho-1+2*t)^2+(beta-2*alpha-kappa-(1-rho)^2) := by
  ring

theorem shifted_energy_high_ratio (beta rho : ℝ) (hb : 1 ≤ beta) (hr : 1/2 ≤ rho) :
    beta-1+2*rho ≤ 4*beta*rho^2 := by
  have h1 : 0 ≤ 2*rho-1 := by linarith
  have h2 : 0 ≤ 2*beta*rho+beta-1 := by nlinarith [mul_nonneg (show 0 ≤ beta by linarith) (show 0 ≤ rho by linarith)]
  nlinarith [mul_nonneg h1 h2]

theorem shifted_energy_ordinary_cap
    (n d Z E : ℝ) (hd : 10000 ≤ d) (hn : n = d^2+d/2)
    (hZ : 0 ≤ Z)
    (hE : E = d*((3*d/2)*(d^2-d)) - Z - 3*n*(3*d/2-1)-n+(3*d/2)^3) :
    E ≤ (151/100)*n*d^2 := by
  have hd0 : 0 ≤ d := by linarith
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have hnk : 0 ≤ n*(3*d/2-1) := mul_nonneg hn0 (by linarith)
  have h3 : (27/8)*d^3 ≤ (1/100)*d^4 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (27/8 : ℝ) ≤ d/100 by linarith) (pow_nonneg hd0 3)]
  have h4 : d^4 ≤ n*d^2 := by
    have hx : d^2 ≤ n := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg d)]
  nlinarith [pow_nonneg hd0 3]

theorem shifted_energy_ordinary_trace
    (n d tau T : ℝ) (hd : 10000 ≤ d) (hn : n = d^2+d/2)
    (ht : tau ≤ n*d/2) (hT : T = tau-d^3+d^2) :
    (99/200)*n*d ≤ -T := by
  have hnd : n*d=d^3+d^2/2 := by rw [hn]; ring
  have hbig : (599/400)*d^2 ≤ d^3/200 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (599/400 : ℝ) ≤ d/200 by linarith) (sq_nonneg d)]
  nlinarith

theorem shifted_energy_ordinary_dimension
    (n d T E S : ℝ) (hn : 0 < n) (hd : 0 < d) (hS : 0 ≤ S)
    (hT : (99/200)*n*d ≤ -T)
    (hE : E ≤ (151/100)*n*d^2) (hcs : T^2 ≤ S*E) :
    4*n/25 ≤ S := by
  have hp : 0 < (151/100)*n*d^2 := by positivity
  have hx : 0 ≤ (99/200)*n*d := by positivity
  have hT2 : ((99/200)*n*d)^2 ≤ T^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ -T+(99/200)*n*d by linarith)]
  have hgap : (4*n/25)*((151/100)*n*d^2) ≤ ((99/200)*n*d)^2 := by
    nlinarith [sq_nonneg (n*d)]
  by_contra! h
  have hprod := mul_le_mul_of_nonneg_left hE hS
  have hstrict := mul_lt_mul_of_pos_right h hp
  linarith

theorem shifted_energy_one_cap
    (n d tau H Z E : ℝ) (hd : 40000 ≤ d) (hn : n = d^2+d/2)
    (ht : 0 ≤ tau) (ht' : tau ≤ n*d) (hZ : 0 ≤ Z)
    (hH : H ≤ n*(3*d/2)*(1+d/160))
    (hE : E = (d+1)*(3*n*d/2+4*tau-d^2/4) +
      6*H-Z-4*tau-3*n*(3*d/2-1)-n-(d/2)^3) :
    E ≤ (39/25)*n*d^2+4*d*tau := by
  have hd0 : 0 ≤ d := by linarith
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have hnd : 0 ≤ n*d := mul_nonneg hn0 hd0
  have hnk : 0 ≤ n*(3*d/2-1) := mul_nonneg hn0 (by linarith)
  have hc : 0 ≤ (d+1)*d^2 := by positivity
  have hbudget : 15*(n*d) ≤ (3/800)*n*d^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 15 ≤ (3/800)*d by linarith) hnd]
  nlinarith [pow_nonneg hd0 3]

theorem shifted_energy_one_trace
    (n d tau T : ℝ) (hd : 40000 ≤ d) (hn : n = d^2+d/2)
    (hT : T = tau+d^3-d^2-d) :
    tau+(999/1000)*n*d ≤ T := by
  have hd0 : 0 ≤ d := by linarith
  have hnd : n*d=d^3+d^2/2 := by rw [hn]; ring
  have hbig : 2*d^2 ≤ d^3/1000 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ d/1000 by linarith) (sq_nonneg d)]
  have hsmall : d ≤ d^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ d/2 by linarith) hd0]
  nlinarith [sq_nonneg d]

theorem shifted_energy_one_dimension
    (n d tau T E S : ℝ) (hn : 0 < n) (hd : 0 < d) (ht : 0 ≤ tau)
    (hS : 0 ≤ S) (hT : tau+(999/1000)*n*d ≤ T)
    (hE : E ≤ (39/25)*n*d^2+4*d*tau) (hcs : T^2 ≤ S*E) :
    3*n/5 ≤ S := by
  have hp : 0 < (39/25)*n*d^2+4*d*tau := by positivity
  have hx : 0 ≤ tau+(999/1000)*n*d := by positivity
  have hT2 : (tau+(999/1000)*n*d)^2 ≤ T^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ T+(tau+(999/1000)*n*d) by linarith)]
  have hgap : (3*n/5)*((39/25)*n*d^2+4*d*tau) ≤ (tau+(999/1000)*n*d)^2 := by
    have hz : 0 ≤ (tau-(201/1000)*n*d)^2+(27/1250)*(n*d)^2 := by positivity
    nlinarith
  by_contra! h
  have hprod := mul_le_mul_of_nonneg_left hE hS
  have hstrict := mul_lt_mul_of_pos_right h hp
  linarith

end Erdos552

#print axioms Erdos552.shifted_energy_trace_ring
#print axioms Erdos552.shifted_energy_complete_square
#print axioms Erdos552.shifted_energy_high_ratio
#print axioms Erdos552.shifted_energy_ordinary_cap
#print axioms Erdos552.shifted_energy_ordinary_trace
#print axioms Erdos552.shifted_energy_ordinary_dimension
#print axioms Erdos552.shifted_energy_one_cap
#print axioms Erdos552.shifted_energy_one_trace
#print axioms Erdos552.shifted_energy_one_dimension
