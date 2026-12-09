import Mathlib

namespace Fleet661

/-- Bilaterally erased coordinates: the normalized label minus the target
radius term is an integer multiple of the pin modulus. -/
theorem bilateral_label_pin_mod (P L x y u v : ℤ) :
    P ∣ (P*x-L*u)^2 + (P*y-L*v)^2 - L^2*(u^2+v^2) := by
  refine ⟨P*(x^2+y^2)-2*L*(x*u+y*v), ?_⟩
  ring

/-- The reverse norm residue is also encoded in the actual label. -/
theorem bilateral_label_target_mod (P L x y u v : ℤ) :
    L ∣ (P*x-L*u)^2 + (P*y-L*v)^2 - P^2*(x^2+y^2) := by
  refine ⟨L*(u^2+v^2)-2*P*(x*u+y*v), ?_⟩
  ring

/-- One pin, one label and one target radius determine the dot product. -/
theorem bilateral_equal_radius_dot (P L x y u v u' v' : ℝ)
    (hP : P ≠ 0) (hL : L ≠ 0)
    (hN : u^2+v^2 = u'^2+v'^2)
    (h : (P*x-L*u)^2+(P*y-L*v)^2 =
      (P*x-L*u')^2+(P*y-L*v')^2) :
    x*u+y*v = x*u'+y*v' := by
  have hz : (2*P*L)*(x*u+y*v-(x*u'+y*v'))=0 := by
    linear_combination L^2*hN-h
  have hn : 2*P*L ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hP) hL
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

/-- Equal norm and equal dot product leave at most two determinant values. -/
theorem bilateral_det_two_values (x y u v u' v' : ℝ)
    (hN : u^2+v^2=u'^2+v'^2) (hD : x*u+y*v=x*u'+y*v') :
    x*v-y*u=x*v'-y*u' ∨ x*v-y*u= -(x*v'-y*u') := by
  have h₁ : (x*v-y*u)^2 = (x^2+y^2)*(u^2+v^2)-(x*u+y*v)^2 := by ring
  have h₂ : (x*v'-y*u')^2 = (x^2+y^2)*(u'^2+v'^2)-(x*u'+y*v')^2 := by ring
  have h₃ : (x*v-y*u)^2=(x*v'-y*u')^2 := by rw [h₁,h₂,hN,hD]
  have hz : ((x*v-y*u)-(x*v'-y*u'))*((x*v-y*u)+(x*v'-y*u'))=0 := by
    linear_combination h₃
  rcases mul_eq_zero.mp hz with he | he
  · exact Or.inl (sub_eq_zero.mp he)
  · right
    linarith

/-- The dot and determinant specify a unique vector at a nonzero pin. -/
theorem bilateral_dot_det_injective (x y u v u' v' : ℝ)
    (hn : x^2+y^2 ≠ 0) (hd : x*u+y*v=x*u'+y*v')
    (he : x*v-y*u=x*v'-y*u') : u=u' ∧ v=v' := by
  have hx : (x^2+y^2)*(u-u')=0 := by linear_combination x*hd-y*he
  have hy : (x^2+y^2)*(v-v')=0 := by linear_combination y*hd+x*he
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hn),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hn)⟩

/-- Two translated reflected copies of a common shell have this actual label. -/
theorem reciprocal_shell_label (a b wx wy ux uy vx vy : ℤ) :
    ((a+wx-ux)-(a+vx))^2 + ((b+wy-uy)-(b+vy))^2 =
      (ux+vx-wx)^2 + (uy+vy-wy)^2 := by ring

end Fleet661
