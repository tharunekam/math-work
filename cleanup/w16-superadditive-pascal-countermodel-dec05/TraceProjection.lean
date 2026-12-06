import Mathlib

namespace W16TraceProjection

/-- The exact projection error from the two Cauchy-Schwarz block bounds. -/
theorem two_block (d A c b X Y : ℝ) (hd : 1 ≤ d)
    (hx : c^2 ≤ A*X) (hy : b^2 ≤ (d-1)*A*Y) :
    (d*c-(c+b))^2 ≤ (d-1)*(d*A*(X+Y)-(c+b)^2) := by
  have h1 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hd)
  have h2 := add_le_add h1 hy
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ d by linarith)
  nlinarith only [h3]

/-- The finite histogram partition bound, using the actual block cardinalities. -/
theorem finite_projection {ι : Type*} (s t : Finset ι) (x : ι → ℝ)
    (d A : ℝ) (hd : 1 ≤ d)
    (hs : (s.card : ℝ) = A) (ht : (t.card : ℝ) = (d-1)*A) :
    (d*(∑ i ∈ s, x i)-((∑ i ∈ s, x i)+(∑ i ∈ t, x i)))^2 ≤
      (d-1)*(d*A*((∑ i ∈ s, x i^2)+(∑ i ∈ t, x i^2))-
        ((∑ i ∈ s, x i)+(∑ i ∈ t, x i))^2) := by
  have h1 : (∑ i ∈ s, x i)^2 ≤ (s.card : ℝ)*(∑ i ∈ s, x i^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : ι => (1 : ℝ)) x
  have h2 : (∑ i ∈ t, x i)^2 ≤ (t.card : ℝ)*(∑ i ∈ t, x i^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq t (fun _ : ι => (1 : ℝ)) x
  rw [hs] at h1
  rw [ht] at h2
  exact two_block d A _ _ _ _ hd h1 h2

end W16TraceProjection

#print axioms W16TraceProjection.two_block
#print axioms W16TraceProjection.finite_projection
