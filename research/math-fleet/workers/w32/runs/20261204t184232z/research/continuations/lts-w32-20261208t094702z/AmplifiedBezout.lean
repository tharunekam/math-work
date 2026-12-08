import Mathlib

namespace Fleet661

/- Explicit Bezout version of the squared-divisor extraction, to avoid importing
   any unverified Gaussian UFD API into this research interface. -/
theorem amplified_divides_conjugate_difference {R : Type*} [CommRing R]
    (g a b c aa bb cc u v : R)
    (hdiv : g^2 ∣ b-c)
    (hnorm : (b-a)*(bb-aa) = (c-a)*(cc-aa))
    (hbez : u*g^2 + v*(c-a) = 1) :
    g^2 ∣ bb-cc := by
  rcases hdiv with ⟨t, ht⟩
  have hz : (c-a)*(bb-cc) = -(g^2*t*(bb-aa)) := by
    calc
      (c-a)*(bb-cc) =
          (b-a)*(bb-aa) - (c-a)*(cc-aa) - (b-c)*(bb-aa) := by ring
      _ = -(g^2*t*(bb-aa)) := by rw [hnorm, ht]; ring
  refine ⟨u*(bb-cc)-v*t*(bb-aa), ?_⟩
  calc
    bb-cc = (u*g^2+v*(c-a))*(bb-cc) := by rw [hbez, one_mul]
    _ = u*g^2*(bb-cc)+v*((c-a)*(bb-cc)) := by ring
    _ = g^2*(u*(bb-cc)-v*t*(bb-aa)) := by rw [hz]; ring

theorem amplified_mul_dvd_of_bezout {R : Type*} [CommRing R]
    (x y d u v : R)
    (hx : x ∣ d) (hy : y ∣ d) (hbez : u*x+v*y=1) :
    x*y ∣ d := by
  rcases hx with ⟨s, hs⟩
  rcases hy with ⟨t, ht⟩
  refine ⟨u*t+v*s, ?_⟩
  calc
    d = (u*x+v*y)*d := by rw [hbez, one_mul]
    _ = u*x*d+v*y*d := by ring
    _ = u*x*(y*t)+v*y*(x*s) := by rw [← ht, ← hs]
    _ = x*y*(u*t+v*s) := by ring

theorem amplified_high_conflict_unique (P X U F r : ℝ)
    (hP : 0 ≤ P) (hr : 0 ≤ r) (hX : X ≤ F) (hU : 1 ≤ U)
    (hgap : P*U ≤ r*X) (hstrict : r*F < P) : False := by
  have h1 : P ≤ P*U := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hU hP
  have h2 : r*X ≤ r*F := mul_le_mul_of_nonneg_left hX hr
  exact (not_lt_of_ge (h1.trans (hgap.trans h2))) hstrict

theorem compensated_phase_cancel {R : Type*} [CommGroup R]
    (s h : R) (hs : s^2 = h) :
    h * (s^2)⁻¹ = 1 := by rw [← hs, mul_inv_cancel]

end Fleet661
