import Mathlib

namespace Fleet661

/-- Complex multiplication multiplies squared Euclidean norms. -/
theorem ladder_norm_mul {R : Type*} [CommRing R] (a b c d : R) :
    (a*c-b*d)^2+(a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2) := by
  ring

/-- Two split components multiply to the squared norm. -/
theorem ladder_split_norm {F : Type*} [Field F] (x y t : F)
    (ht : t^2 = -1) : (x+y*t)*(x-y*t)=x^2+y^2 := by
  linear_combination -y^2*ht

/-- A split evaluation respects Gaussian multiplication. -/
theorem ladder_split_mul {F : Type*} [Field F] (a b c d t : F)
    (ht : t^2 = -1) :
    (a*c-b*d)+(a*d+b*c)*t=(a+b*t)*(c+d*t) := by
  linear_combination -b*d*ht

/-- Opposite split zeros and unit residual components force the mixed norm to be a unit. -/
theorem ladder_mixed_components_nonzero {F : Type*} [Field F]
    (a b c d x y z w : F) (ha : a=0) (hd : d=0)
    (hb : b≠0) (hc : c≠0) (hy : y≠0) (hz : z≠0) :
    (a*x-c*z)*(b*y-d*w)≠0 := by
  rw [ha, hd, zero_mul, zero_mul, zero_sub, sub_zero]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc hz)) (mul_ne_zero hb hy)

/-- A smaller prime-power layer with unit residual cannot meet a higher layer. -/
theorem ladder_power_layer_disjoint (q a b : ℤ) (i j : ℕ)
    (hq : q≠0) (ha : ¬ q ∣ a) (hij : i<j) :
    q^i*a ≠ q^j*b := by
  intro he
  have hj : j=i+(j-i-1)+1 := by omega
  rw [hj,pow_succ,pow_add] at he
  have hh : q^i*(a-q*(q^(j-i-1)*b))=0 := by
    linear_combination he
  apply ha
  exact ⟨q^(j-i-1)*b, sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hq))⟩

/-- Common complex multiplication transports actual squared distance labels. -/
theorem ladder_distance_transport {R : Type*} [CommRing R]
    (a b c d x y : R) :
    ((x*a-y*b)-(x*c-y*d))^2+((x*b+y*a)-(x*d+y*c))^2 =
      (x^2+y^2)*((a-c)^2+(b-d)^2) := by
  ring

end Fleet661
