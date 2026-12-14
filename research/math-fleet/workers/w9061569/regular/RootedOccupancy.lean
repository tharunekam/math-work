import Mathlib

open scoped BigOperators
namespace Erdos552

theorem rooted_cell_unique {V : Type*} (adj : V → V → Prop)
    (unique : ∀ {a b x y : V}, a ≠ b → adj a x → adj b x →
      adj a y → adj b y → x = y)
    {v w i j : V} (hv : v ≠ w)
    (hvi : adj v i) (hwi : adj w i)
    (hvj : adj v j) (hwj : adj w j) : i = j :=
  unique hv hvi hwi hvj hwj

theorem rooted_occupancy_integer_gap (x k : ℤ) :
    0 ≤ (x-k)*(x-k-1) := by
  by_cases h : x ≤ k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem rooted_occupancy_support {ι : Type*} (s : Finset ι)
    (x : ι → ℤ) (k : ℤ) :
    (2*k+1)*(∑ i ∈ s, x i) - k*(k+1)*(s.card : ℤ) ≤
      ∑ i ∈ s, (x i)^2 := by
  have h : ∀ i ∈ s, (2*k+1)*x i - k*(k+1) ≤ (x i)^2 := by
    intro i _
    nlinarith [rooted_occupancy_integer_gap (x i) k]
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  simpa [nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hs

theorem rooted_occupancy_support_identity (p q r k : ℤ) :
    p*q*(q-1)+2*q*r-(2*k*(p*q+r)-k*(k+1)*p) =
      p*(q-k)*(q-k-1)+2*(q-k)*r := by ring

theorem rooted_occupancy_dense_debit (f z Q k : ℝ)
    (hf : 0 < f) (hc : z^2 ≤ f*Q) :
    z^2/f-(2*k+3)*z+(k+1)*(k+2)*f ≤
      Q-(2*k+3)*z+(k+1)*(k+2)*f := by
  have h : z^2/f ≤ Q := (div_le_iff₀ hf).2 (by simpa [mul_comm] using hc)
  linarith

theorem rooted_occupancy_joint_product (F Z D K R : ℝ)
    (hF : 0 ≤ F) (hC : Z^2 ≤ F*D) (hB : K+D ≤ R) :
    Z^2 ≤ F*(R-K) := by
  have h : 0 ≤ F*(R-K-D) := mul_nonneg hF (by linarith)
  nlinarith

theorem rooted_occupancy_envelope_lower (a t : ℝ)
    (ht : 0 ≤ t) (ha : t ≤ a) :
    a*(1-a)+a*t ≤ t+(a-t)*(1-a+t) := by
  nlinarith [mul_nonneg ht (sub_nonneg.mpr ha)]

theorem rooted_occupancy_envelope_upper (a t : ℝ)
    (ha : a ≤ t) (ht : t ≤ 1) :
    a*(1-a)+a*t+(t-a) ≤ t+(t-a)*(1-t+a) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht)]

theorem rooted_occupancy_nearest_separation :
    (1/8 : ℝ) ≤ 1/4 ∧ (3/10 : ℝ)^2 ≤ 1/8 ∧
      (1/8 : ℝ)+2*(3/10)^2 > 1/4 := by norm_num

end Erdos552
#print axioms Erdos552.rooted_cell_unique
#print axioms Erdos552.rooted_occupancy_integer_gap
#print axioms Erdos552.rooted_occupancy_support
#print axioms Erdos552.rooted_occupancy_support_identity
#print axioms Erdos552.rooted_occupancy_dense_debit
#print axioms Erdos552.rooted_occupancy_joint_product
#print axioms Erdos552.rooted_occupancy_envelope_lower
#print axioms Erdos552.rooted_occupancy_envelope_upper
#print axioms Erdos552.rooted_occupancy_nearest_separation
