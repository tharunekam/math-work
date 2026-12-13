import Mathlib

namespace Erdos552

theorem small_quadratic_fifth_coefficient
    (A alpha gamma a B : ℝ) :
    ((2-3*gamma)*alpha+5*alpha^2+4*a*alpha-B-a+gamma) -
      ((2-A^2-2*A+(4*A+2)*alpha+2*alpha^2)+a*(A+3*alpha)-
        (B+2)-3*(gamma-1)*(alpha-gamma)-a*(B+1)) =
    A^2+2*A-(4*A+3)*alpha+3*alpha^2+a*(alpha-A+B)-3*gamma^2+4*gamma := by
  ring

theorem small_quadratic_product_ledger (a B alpha gamma : ℝ)
    (hE : a*(3/2-2*alpha)=2*(gamma-1)^2)
    (h2 : a*(alpha-1-B)=2*(gamma-1)) :
    gamma^2=1-a*(B+1/4) := by
  nlinarith only [hE,h2]

theorem small_quadratic_positive_ledger (a B alpha gamma : ℝ)
    (hE : a*(3/2-2*alpha)=2*(gamma-1)^2)
    (h2 : a*(alpha-1-B)=2*(gamma-1))
    (hP : 0≤5/4-5*alpha+3*alpha^2+a*(alpha-1/2+B)-3*gamma^2+4*gamma) :
    0≤5/4-5*alpha+3*alpha^2-5*gamma^2+6*gamma := by
  nlinarith only [hE,h2,hP]

theorem small_quadratic_distance_bound (a alpha gamma : ℝ)
    (ha : 1≤a) (hα : alpha≤1/2)
    (hE : a*(3/2-2*alpha)=2*(gamma-1)^2) :
    a≤4*(gamma-1)^2 := by
  have hm := mul_le_mul_of_nonneg_left
    (show (1/2:ℝ)≤3/2-2*alpha by linarith) (show 0≤a by linarith)
  nlinarith only [hm,hE]

theorem small_quadratic_gamma_bound (a alpha gamma : ℝ)
    (ha : 1≤a) (hα0 : 0≤alpha) (hα1 : alpha≤1/2)
    (hE : a*(3/2-2*alpha)=2*(gamma-1)^2)
    (hP : 0≤5/4-5*alpha+3*alpha^2-5*gamma^2+6*gamma) :
    gamma≤1/2 := by
  have hd := small_quadratic_distance_bound a alpha gamma ha hα1 hE
  by_contra! hg
  have hg2 : 3/2≤gamma := by
    by_contra! hg2
    have hm := mul_pos (show 0<gamma-1/2 by linarith)
      (show 0<3/2-gamma by linarith)
    nlinarith only [hm,hd,ha]
  have hα := mul_nonneg hα0 (show 0≤5-3*alpha by linarith)
  have hγ := mul_nonneg (show 0≤gamma-3/2 by linarith)
    (show 0≤5*gamma+3/2 by linarith)
  nlinarith only [hα,hγ,hP]

theorem small_quadratic_trace_bound (a alpha gamma : ℝ)
    (ha : 1≤a) (hα : alpha≤1/2)
    (hγ0 : 0≤gamma) (hγ1 : gamma≤1/2)
    (hE : a*(3/2-2*alpha)=2*(gamma-1)^2) :
    a≤4 := by
  have hd := small_quadratic_distance_bound a alpha gamma ha hα hE
  have hm := mul_nonneg hγ0 (show 0≤2-gamma by linarith)
  nlinarith only [hm,hd]

theorem small_quadratic_integral_contradiction
    (a B : ℤ) (alpha gamma : ℝ)
    (ha : 0<a) (hα0 : 0≤alpha) (hα1 : alpha≤1/2) (hγ0 : 0≤gamma)
    (hE : (a:ℝ)*(3/2-2*alpha)=2*(gamma-1)^2)
    (h2 : (a:ℝ)*(alpha-1-(B:ℝ))=2*(gamma-1))
    (hP : 0≤5/4-5*alpha+3*alpha^2+(a:ℝ)*(alpha-1/2+(B:ℝ))-3*gamma^2+4*gamma)
    (hT : 2*alpha-1/2≤3*gamma) : False := by
  have haR : (1:ℝ)≤(a:ℝ) := by exact_mod_cast (show (1:ℤ)≤a by omega)
  have hP' := small_quadratic_positive_ledger (a:ℝ) (B:ℝ) alpha gamma hE h2 hP
  have hγ1 := small_quadratic_gamma_bound (a:ℝ) alpha gamma haR hα0 hα1 hE hP'
  have haR4 := small_quadratic_trace_bound (a:ℝ) alpha gamma haR hα1 hγ0 hγ1 hE
  have ha4 : a≤4 := by exact_mod_cast haR4
  have hL := small_quadratic_product_ledger (a:ℝ) (B:ℝ) alpha gamma hE h2
  have hγsq : gamma^2≤1/4 := by
    have hm := mul_nonneg (show 0≤1/2-gamma by linarith) (show 0≤1/2+gamma by linarith)
    nlinarith only [hm]
  have hIeq : ((4-a*(4*B+1):ℤ):ℝ)=4*gamma^2 := by push_cast; nlinarith only [hL]
  have hI0 : (0:ℤ)≤4-a*(4*B+1) := by
    exact_mod_cast (show (0:ℝ)≤((4-a*(4*B+1):ℤ):ℝ) by rw [hIeq]; positivity)
  have hI1 : 4-a*(4*B+1)≤(1:ℤ) := by
    exact_mod_cast (show ((4-a*(4*B+1):ℤ):ℝ)≤(1:ℝ) by rw [hIeq]; linarith)
  interval_cases a
  · omega
  · omega
  · have hB : B=0 := by omega
    subst B
    norm_num at hL hE
    have hm := mul_nonneg hγ0 (show 0≤1/2-gamma by linarith)
    have hγ : gamma=1/2 := by nlinarith only [hL,hm,hγ1]
    rw [hγ] at hE
    nlinarith only [hE,hα1]
  · have hB : B=0 := by omega
    subst B
    norm_num at hL hE
    have hγ : gamma=0 := by nlinarith only [hL,sq_nonneg gamma]
    rw [hγ] at hE hT
    nlinarith only [hE,hT]

end Erdos552
#print axioms Erdos552.small_quadratic_fifth_coefficient
#print axioms Erdos552.small_quadratic_product_ledger
#print axioms Erdos552.small_quadratic_positive_ledger
#print axioms Erdos552.small_quadratic_distance_bound
#print axioms Erdos552.small_quadratic_gamma_bound
#print axioms Erdos552.small_quadratic_trace_bound
#print axioms Erdos552.small_quadratic_integral_contradiction
