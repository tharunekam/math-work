namespace Fleet661

/-- Multiplication of Gaussian integer coordinates multiplies squared norms. -/
theorem rotationProduct_mul_norm (a b c d : ℤ) :
    (a*c-b*d)^2+(a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2) := by ring

/-- A nonzero scalar CRT factor has at least the square of its scalar modulus. -/
theorem rotationProduct_factor_lower (C T : ℤ) (h : C ∣ T) (hT : T ≠ 0) :
    C^2 ≤ 1+T^2 := by
  obtain ⟨k,hk⟩ := h
  have hk0 : k ≠ 0 := by
    intro hz
    apply hT
    rw [hk, hz, mul_zero]
  have hb := pinnedRotation_scalar_lower C k 0 (Or.inl hk0)
  have hb' : C^2 ≤ T^2 := by simpa [← hk] using hb
  linarith

/-- The lower bound multiplies over independent CRT-constrained factors. -/
theorem rotationProduct_norm_lower {ι : Type*} (S : Finset ι) (C T : ι → ℤ)
    (h : ∀ i ∈ S, C i ∣ T i ∧ T i ≠ 0) :
    (∏ i ∈ S, C i ^ 2) ≤ ∏ i ∈ S, (1+T i ^ 2) := by
  exact Finset.prod_le_prod (fun i _ => sq_nonneg (C i))
    (fun i hi => rotationProduct_factor_lower (C i) (T i) (h i hi).1 (h i hi).2)

/-- Algebraic elimination of the product norm for a strictly subperiod lift.
U represents the numerator M^(2b) and E the product of variable-slot primes. -/
theorem rotationProduct_buffer_cost (M E s X U P : ℝ)
    (hs : 0 < s) (hE : 0 < E) (hX : X < M^2*s^2)
    (hL : s*P ≤ 4*X) (hP : U ≤ E^2*P) :
    U < 4*E^2*M^2*s := by
  have h1 := mul_le_mul_of_nonneg_left hP (le_of_lt hs)
  have h2 := mul_le_mul_of_nonneg_left hL (sq_nonneg E)
  have h3 := mul_lt_mul_of_pos_left hX (show 0 < 4*E^2 by positivity)
  have hh : s*U < s*(4*E^2*M^2*s) := by nlinarith only [h1,h2,h3]
  exact (mul_lt_mul_left hs).mp hh

/-- An attained circle fiber of one pin has at most two points per distance
from any distinct second pin. The conclusion is the actual image count. -/
theorem rotationProduct_circle_second_pin (A : Finset (ℝ × ℝ))
    (x y x' y' L : ℝ) (hpin : x ≠ x' ∨ y ≠ y')
    (hcircle : ∀ a ∈ A, (a.1-x)^2+(a.2-y)^2=L) :
    A.card ≤ 2*(A.image (fun a => (a.1-x')^2+(a.2-y')^2)).card := by
  by_contra hn
  obtain ⟨a,ha,b,hb,c,hc,hd1,hd2,hdet⟩ :=
    fixed_real_color_small_pin_noncollinear_triple A x' y' (not_le.mp hn)
  let u := b.1-a.1
  let v := b.2-a.2
  let s := c.1-a.1
  let t := c.2-a.2
  change u*t-v*s ≠ 0 at hdet
  have hb0 : u^2+v^2 = 2*((x-a.1)*u+(y-a.2)*v) := by
    dsimp [u,v]
    linear_combination (hcircle b hb) - (hcircle a ha)
  have hc0 : s^2+t^2 = 2*((x-a.1)*s+(y-a.2)*t) := by
    dsimp [s,t]
    linear_combination (hcircle c hc) - (hcircle a ha)
  have hb1 : u^2+v^2 = 2*((x'-a.1)*u+(y'-a.2)*v) := by
    dsimp [u,v]
    linear_combination -hd1
  have hc1 : s^2+t^2 = 2*((x'-a.1)*s+(y'-a.2)*t) := by
    dsimp [s,t]
    linear_combination -hd2
  have hC := circle_three_center_cramer u v s t (x-a.1) (y-a.2) hb0 hc0
  have hC' := circle_three_center_cramer u v s t (x'-a.1) (y'-a.2) hb1 hc1
  have hx : (2*(u*t-v*s))*((x-a.1)-(x'-a.1))=0 := by
    linear_combination hC.1 - hC'.1
  have hy : (2*(u*t-v*s))*((y-a.2)-(y'-a.2))=0 := by
    linear_combination hC.2 - hC'.2
  have hd : 2*(u*t-v*s) ≠ 0 := mul_ne_zero (by norm_num) hdet
  have hx' := (mul_eq_zero.mp hx).resolve_left hd
  have hy' := (mul_eq_zero.mp hy).resolve_left hd
  rcases hpin with h | h
  · exact h (by linarith)
  · exact h (by linarith)

end Fleet661
