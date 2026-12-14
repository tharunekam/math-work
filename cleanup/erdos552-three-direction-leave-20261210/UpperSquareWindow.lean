import Mathlib

/-! Scalar lemmas for the upper-square directional affine leave case.
No graph-level formalization or prime-adic conclusion is claimed here. -/

namespace Erdos552.UpperSquareWindow

/-- The degree identity in the trace-divisible upper-square case. -/
theorem rearrange (q k s t : ℤ) (hk : k = s * t)
    (he : (q - 1) * (s * s - q) = k * (q - k)) :
    q * (q - 1 + k) = s * s * (q - 1 + t * t) := by
  rw [hk] at he ⊢
  linear_combination -he

/-- The scalar inequalities force Q < P² in the factored prime-power case.
The lower bound on t is supplied by the separate odd-prime congruence. -/
theorem strict_window (P Q R t : ℤ) (hP : 2 ≤ P) (hR0 : 0 ≤ R)
    (hR : Q < R * R) (ht : Q ≤ t + 1) (hk : R * t < P * Q) :
    Q < P * P := by
  by_contra! hQ
  have hRP : P + 1 ≤ R := by
    by_contra! hn
    have hle : R ≤ P := by omega
    have hm := mul_le_mul hle hle hR0 (show 0 ≤ P by omega)
    linarith
  have hqp : P + 1 ≤ Q := by
    have hm := mul_le_mul_of_nonneg_left hP (show 0 ≤ P by omega)
    nlinarith
  have htp : P ≤ t := by omega
  have hm := mul_le_mul_of_nonneg_right hRP (show 0 ≤ t by omega)
  have hn := mul_le_mul_of_nonneg_left ht (show 0 ≤ P by omega)
  nlinarith

/-- Both CRT factors exceed P once the positive complementary coefficients
are multiples of P. Congruence cancellation is external to this lemma. -/
theorem split_bounds (A B P x y : ℕ)
    (hP : 0 < P) (hx : 0 < x) (hy : 0 < y)
    (hxB : x < B) (hyA : y < A)
    (hxd : P ∣ x) (hyd : P ∣ A - y) :
    P < A ∧ P < B := by
  obtain ⟨u, hu⟩ := hxd
  obtain ⟨v, hv⟩ := hyd
  have hu0 : 1 ≤ u := by
    by_contra! h
    have hu' : u = 0 := by omega
    simp [hu'] at hu
    omega
  have hv0 : 1 ≤ v := by
    by_contra! h
    have hv' : v = 0 := by omega
    simp [hv'] at hv
    omega
  have hm := Nat.mul_le_mul_left P hu0
  have hn := Nat.mul_le_mul_left P hv0
  simp only [Nat.mul_one] at hm hn
  omega

end Erdos552.UpperSquareWindow

#print axioms Erdos552.UpperSquareWindow.rearrange
#print axioms Erdos552.UpperSquareWindow.strict_window
#print axioms Erdos552.UpperSquareWindow.split_bounds
