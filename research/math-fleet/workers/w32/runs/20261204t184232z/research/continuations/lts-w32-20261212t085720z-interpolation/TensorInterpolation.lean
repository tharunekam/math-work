namespace Fleet661TensorInterpolation

theorem gaussian_sum_norm_transport (a b c d x y : ℤ)
    (h : a^2+b^2=c^2+d^2) :
    (a*x-b*y)^2+(a*y+b*x)^2=(c*x-d*y)^2+(c*y+d*x)^2 := by
  calc
    _ = (a^2+b^2)*(x^2+y^2) := by ring
    _ = (c^2+d^2)*(x^2+y^2) := by rw [h]
    _ = _ := by ring

theorem opposite_tail_norm (a b c d x y : ℤ) :
    ((a*x-b*y)+(c*x+d*y))^2+((a*y+b*x)+(d*x-c*y))^2 =
      (x^2+y^2)*(a^2+b^2+c^2+d^2)+
      2*((a*c+b*d)*(x^2-y^2)-2*(b*c-a*d)*x*y) := by ring

theorem tail_coefficient_injective (s t u v s' t' u' : ℤ)
    (h₁ : s+2*t=s'+2*t') (h₂ : s-2*t=s'-2*t')
    (h₃ : v-4*u=v-4*u') : s=s' ∧ t=t' ∧ u=u' := by
  omega

theorem same_tail_norm_zero {F : Type*} [CommRing F] (a b c d x y : F)
    (hxy : x^2+y^2=0) :
    ((a*x-b*y)+(c*x-d*y))^2+((a*y+b*x)+(c*y+d*x))^2=0 := by
  calc
    _ = (x^2+y^2)*((a+c)^2+(b+d)^2) := by ring
    _ = 0 := by rw [hxy, zero_mul]

theorem opposite_tail_norm_nonzero {F : Type*} [Field F] (a b c d x y : F)
    (h2 : (2:F) ≠ 0) (hxy : x^2+y^2=0) (hx : x ≠ 0)
    (ha : a^2+b^2 ≠ 0) (hb : c^2+d^2 ≠ 0) :
    ((a*x-b*y)+(c*x+d*y))^2+((a*y+b*x)+(d*x-c*y))^2 ≠ 0 := by
  have hy : y^2 = -(x^2) := by linear_combination hxy
  have hp : ((a*c+b*d)*x-(b*c-a*d)*y)*((a*c+b*d)*x+(b*c-a*d)*y) =
      x^2*(a^2+b^2)*(c^2+d^2) := by
    calc
      _ = (a*c+b*d)^2*x^2-(b*c-a*d)^2*y^2 := by ring
      _ = _ := by rw [hy]; ring
  have hf : (a*c+b*d)*x-(b*c-a*d)*y ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx) ha) hb) hp.symm
  have he : ((a*x-b*y)+(c*x+d*y))^2+((a*y+b*x)+(d*x-c*y))^2 =
      2*2*x*((a*c+b*d)*x-(b*c-a*d)*y) := by
    calc
      _ = (x^2+y^2)*(a^2+b^2+c^2+d^2)+
        2*((a*c+b*d)*(x^2-y^2)-2*(b*c-a*d)*x*y) := by ring
      _ = _ := by rw [hxy, hy]; ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) hx) hf


theorem opposite_tail_collision_diff_norm_zero {F : Type*} [Field F]
    (a b c d e f x y : F)
    (h2 : (2:F) ≠ 0) (hxy : x^2+y^2=0) (hx : x ≠ 0)
    (ha : a^2+b^2 ≠ 0)
    (heq : ((a*x-b*y)+(c*x+d*y))^2+((a*y+b*x)+(d*x-c*y))^2 =
      ((a*x-b*y)+(e*x+f*y))^2+((a*y+b*x)+(f*x-e*y))^2) :
    (c-e)^2+(d-f)^2=0 := by
  by_contra hn
  apply opposite_tail_norm_nonzero a b (c-e) (d-f) x y h2 hxy hx ha hn
  calc
    _ = (((a*x-b*y)+(c*x+d*y))^2+((a*y+b*x)+(d*x-c*y))^2) -
        (((a*x-b*y)+(e*x+f*y))^2+((a*y+b*x)+(f*x-e*y))^2) +
        (x^2+y^2)*(a^2+b^2+2*(e^2+f^2)-2*(c*e+d*f)) := by ring
    _ = 0 := by rw [heq, sub_self, hxy, zero_mul, add_zero]

end Fleet661TensorInterpolation
