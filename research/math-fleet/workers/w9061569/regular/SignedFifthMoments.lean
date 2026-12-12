import Mathlib

namespace Erdos552

theorem signed_fifth_regular_ledger
    (n d h k tau H T1 T3 T5 : ℝ)
    (hn : n = d^2 + h) (hk : k = n - 1 - d*(d-1))
    (h1 : T1 = n - (2*d+1))
    (h3 : T3 = n*(12*d+1) + 8*tau - (2*d+1)^3)
    (h5 : T5 = n + 40*n*d + 80*tau + 80*n*d*(2*d-1) +
      32*(n*d*(n+2*(d-1)-2*k) - 2*(d-1)*(n*d-tau) + H)
      - (2*d+1)^5) :
    T5 - 2*(4*d+1)*T3 + (4*d+1)^2*T1 =
      32*H - 16*d*h*(2*h-d) := by
  rw [h5, h3, h1, hk, hn]
  ring

theorem signed_fifth_cubic_gap
    (n d h tau T1 T3 : ℝ)
    (hn : n = d^2 + h)
    (h1 : T1 = n - (2*d+1))
    (h3 : T3 = n*(12*d+1) + 8*tau - (2*d+1)^3) :
    T3 - (4*d+1)*T1 = 8*tau + 4*d*(2*h-d) := by
  rw [h3, h1, hn]
  ring

theorem signed_fifth_two_sector
    (q a b u v : ℝ) :
    (a^2*u+b^2*v) - 2*q*(a*u+b*v) + q^2*(u+v) =
      (a+b-2*q)*((a*u+b*v)-q*(u+v)) -
      (a-q)*(b-q)*(u+v) := by
  ring

theorem signed_fifth_variance_identity
    (q T1 T3 T5 : ℝ) :
    T1*T5-T3^2 = T1*(T5-2*q*T3+q^2*T1) - (T3-q*T1)^2 := by
  ring

theorem signed_fifth_negative_cost
    (x y R : ℝ) (hy : 0 ≤ y) (hR : y ≤ R) :
    -R * max (-x) 0 ≤ x*y := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right (neg_nonpos.mpr hx), mul_zero]
    exact mul_nonneg hx hy
  · have hx' : x ≤ 0 := le_of_lt (lt_of_not_ge hx)
    rw [max_eq_left (neg_nonneg.mpr hx')]
    calc
      -R * -x = x * R := by ring
      _ ≤ x*y := mul_le_mul_of_nonpos_left hR hx'

theorem signed_fifth_sum_negative_cost
    {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (R : ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i) (hR : ∀ i ∈ s, y i ≤ R) :
    -R * (∑ i ∈ s, max (-x i) 0) ≤ ∑ i ∈ s, x i * y i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => signed_fifth_negative_cost (x i) (y i) R (hy i hi) (hR i hi))

theorem signed_fifth_rich_variance
    (n d t H gap correction : ℝ)
    (hn : 0 ≤ n) (hd : 0 ≤ d) (ht : 0 ≤ t) (htn : t ≤ n)
    (hH : 32*H ≤ 8*n*d^2) (hc : 0 ≤ correction)
    (hg : 4*n*d ≤ gap) :
    t*(32*H-correction)-gap^2 ≤ -8*n^2*d^2 := by
  have hA : t*(32*H-correction) ≤ t*(8*n*d^2) :=
    mul_le_mul_of_nonneg_left (by linarith) ht
  have hB : t*(8*n*d^2) ≤ n*(8*n*d^2) :=
    mul_le_mul_of_nonneg_right htn (by positivity)
  have hC : 0 ≤ 4*n*d := by positivity
  have hD : (4*n*d)^2 ≤ gap^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ gap+4*n*d by linarith)]
  nlinarith

end Erdos552

#print axioms Erdos552.signed_fifth_regular_ledger
#print axioms Erdos552.signed_fifth_cubic_gap
#print axioms Erdos552.signed_fifth_two_sector
#print axioms Erdos552.signed_fifth_variance_identity
#print axioms Erdos552.signed_fifth_negative_cost
#print axioms Erdos552.signed_fifth_sum_negative_cost
#print axioms Erdos552.signed_fifth_rich_variance
