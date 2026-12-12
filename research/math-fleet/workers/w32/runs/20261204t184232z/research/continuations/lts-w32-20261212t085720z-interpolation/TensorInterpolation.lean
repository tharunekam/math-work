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
  exact ⟨by linarith, by linarith, by linarith⟩

end Fleet661TensorInterpolation
