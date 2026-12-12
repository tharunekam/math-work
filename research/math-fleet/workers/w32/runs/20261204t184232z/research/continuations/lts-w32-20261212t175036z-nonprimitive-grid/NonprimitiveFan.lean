import Mathlib

namespace Fleet661NonprimitiveFan

/-- If u and v have a supplied Bezout identity, an integral numerator
    relation forces the reduced denominator to divide the scale. -/
theorem bezout_scale_dvd (u v L k s t : ℤ)
    (hB : s*u+t*v=1) (h : u*L=v*k) : v ∣ L := by
  refine ⟨s*k+t*L, ?_⟩
  calc
    L = (s*u+t*v)*L := by rw [hB, one_mul]
    _ = s*(u*L)+v*(t*L) := by ring
    _ = v*(s*k+t*L) := by rw [h]; ring

/-- Common denominators of the two summands are common denominators
    of the sum; this is the elementary lcm-transfer interface. -/
theorem common_denominator_transfer (u v a w c q L α β s t : ℤ)
    (hw0 : w ≠ 0) (hq0 : q ≠ 0)
    (h : u*w*q=a*v*q+c*v*w)
    (hw : L=w*α) (hq : L=q*β)
    (hB : s*u+t*v=1) : v ∣ L := by
  have h0 : u*w*q-a*v*q-c*v*w=0 := by rw [h]; ring
  have hw' : L-w*α=0 := sub_eq_zero.mpr hw
  have hq' : L-q*β=0 := sub_eq_zero.mpr hq
  have hz : (u*L-v*(a*α+c*β))*(w*q)=0 := by
    calc
      _ = L*(u*w*q-a*v*q-c*v*w)
          + a*v*q*(L-w*α) + c*v*w*(L-q*β) := by ring
      _ = 0 := by rw [h0, hw', hq']; ring
  have hn : u*L=v*(a*α+c*β) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (mul_ne_zero hw0 hq0))
  exact bezout_scale_dvd u v L (a*α+c*β) s t hB hn

/-- An integer horizontal displacement cannot cancel the square of
    the reduced rational ordinate denominator. Explicit Bezout witness. -/
theorem squared_ordinate_den_bezout (X c q s t : ℤ)
    (hB : s*c+t*q=1) :
    (X^2*q^2+c^2)*(s^3*c+3*s^2*t*q) +
      q^2*(3*s*t^2*c+t^3*q-X^2*(s^3*c+3*s^2*t*q))=1 := by
  calc
    _ = (s*c+t*q)^3 := by ring
    _ = 1 := by rw [hB]; norm_num

/-- Two distinct scales at a pin can share a label only through the
    second root of the quadratic on the target ray. -/
theorem ray_distance_factor (a b u r s : ℝ)
    (h : (a+r)^2+(b-r*u)^2=(a+s)^2+(b-s*u)^2) :
    (r-s)*((1+u^2)*(r+s)+2*(a-b*u))=0 := by
  calc
    _ = ((a+r)^2+(b-r*u)^2)-((a+s)^2+(b-s*u)^2) := by ring
    _ = 0 := sub_eq_zero.mpr h

theorem ray_three_same_label (a b u r s t : ℝ)
    (hrs : (a+r)^2+(b-r*u)^2=(a+s)^2+(b-s*u)^2)
    (hrt : (a+r)^2+(b-r*u)^2=(a+t)^2+(b-t*u)^2) :
    r=s ∨ r=t ∨ s=t := by
  by_cases h1 : r=s
  · exact Or.inl h1
  by_cases h2 : r=t
  · exact Or.inr (Or.inl h2)
  have hs := (mul_eq_zero.mp (ray_distance_factor a b u r s hrs)).resolve_left
    (sub_ne_zero.mpr h1)
  have ht := (mul_eq_zero.mp (ray_distance_factor a b u r t hrt)).resolve_left
    (sub_ne_zero.mpr h2)
  have hz : (1+u^2)*(s-t)=0 := by linear_combination hs-ht
  have hp : (1+u^2 : ℝ) ≠ 0 := by positivity
  exact Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp)))

theorem reflection_pair_sq (j u : ℚ) :
    (j-(-j))^2+(j*u-j*u)^2=(2*j)^2 := by ring

end Fleet661NonprimitiveFan
