import Mathlib

namespace Erdos552

theorem vacancy_twelve_row_T0 (n0 n1 l0 l1 : ℤ)
    (h0 : 0 ≤ n0) (h1 : 0 ≤ n1) (h2 : 0 ≤ l0) (h3 : 0 ≤ l1)
    (hd : n0+n1+l0+l1=5)
    (hr : -4*n0-3*n1+l1=-7) :
    0 ≤ 33-93*n1+20*l0+123*l1 := by
  have h4 : n0 ≤ 5 := by omega
  have h5 : n1 ≤ 5 := by omega
  interval_cases n0 <;> interval_cases n1 <;> omega

theorem vacancy_twelve_row_T1 (n0 n1 l0 l1 : ℤ)
    (h0 : 0 ≤ n0) (h1 : 0 ≤ n1) (h2 : 0 ≤ l0) (h3 : 0 ≤ l1)
    (hd : n0+n1+l0+l1=6)
    (hr : -4*n0-3*n1+l1=-4) :
    0 ≤ -90+93*n0+69*l0-24*l1 := by
  have h4 : n0 ≤ 6 := by omega
  have h5 : n1 ≤ 6 := by omega
  interval_cases n0 <;> interval_cases n1 <;> omega

theorem vacancy_twelve_row_V0 (n0 n1 l0 l1 : ℤ)
    (h0 : 0 ≤ n0) (h1 : 0 ≤ n1) (h2 : 0 ≤ l0) (h3 : 0 ≤ l1)
    (hd : n0+n1+l0+l1=8)
    (hr : -4*n0-3*n1+l1=2) :
    0 ≤ 99-20*n0-69*n1-6*l1 := by
  have h4 : n0 ≤ 8 := by omega
  have h5 : n1 ≤ 8 := by omega
  interval_cases n0 <;> interval_cases n1 <;> omega

theorem vacancy_twelve_row_V1 (n0 n1 l0 l1 : ℤ)
    (h0 : 0 ≤ n0) (h1 : 0 ≤ n1) (h2 : 0 ≤ l0) (h3 : 0 ≤ l1)
    (hd : n0+n1+l0+l1=9)
    (hr : -4*n0-3*n1+l1=5) :
    0 ≤ -24-123*n0+24*n1+6*l0 := by
  have h4 : n0 ≤ 9 := by omega
  have h5 : n1 ≤ 9 := by omega
  interval_cases n0 <;> interval_cases n1 <;> omega

theorem vacancy_twelve_dual_budget (q E T V P a01 a02 a03 a12 a13 a23 : ℤ)
    (hT : T ≤ 2*q+E) (hV : V ≤ 10*q+E) (hP : 10*q-E ≤ P)
    (h01 : -E ≤ a01) (h02 : a02 ≤ E) (h03 : a03 ≤ E)
    (h12 : a12 ≤ E) (h13 : -E ≤ a13) (h23 : -E ≤ a23)
    (hdual : 0 ≤ 33*T+99*V-123*P-93*a01+20*a02+123*a03+
      69*a12-24*a13-6*a23) :
    174*q ≤ 590*E := by omega

end Erdos552

#print axioms Erdos552.vacancy_twelve_row_T0
#print axioms Erdos552.vacancy_twelve_row_T1
#print axioms Erdos552.vacancy_twelve_row_V0
#print axioms Erdos552.vacancy_twelve_row_V1
#print axioms Erdos552.vacancy_twelve_dual_budget
