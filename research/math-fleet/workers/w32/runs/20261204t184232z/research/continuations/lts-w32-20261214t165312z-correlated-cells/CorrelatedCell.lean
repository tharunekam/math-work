namespace W32CorrelatedCell

def norm (x y : ℤ) : ℤ := x^2 - x*y + y^2

def det (x y u v : ℤ) : ℤ := x*v-y*u

theorem perpendicular_step (x y u v p q i j : ℤ) :
    det x y (q*i*x+p*j*u) (q*i*y+p*j*v) = p*j*det x y u v := by
  unfold det
  ring

theorem norm_det_identity (x y u v : ℤ) :
    4*norm x y*norm u v =
      (2*x*u-x*v-y*u+2*y*v)^2 + 3*(det x y u v)^2 := by
  unfold norm det
  ring

theorem reflected_sum (x y u v : ℤ) :
    det x y u v + det x y (u-v) (-v) = -y*(2*u-v) := by
  unfold det
  ring

theorem reflected_difference (x y u v : ℤ) :
    det x y u v - det x y (u-v) (-v) = (2*x-y)*v := by
  unfold det
  ring

theorem abs_sum_of_signed_bounds (s t M : ℝ)
    (h1 : |s-t| ≤ M) (h2 : |s+t| ≤ M) : |s|+|t| ≤ M := by
  have h1a : s-t ≤ M := (le_abs_self _).trans h1
  have h1b : -(s-t) ≤ M := (neg_le_abs _).trans h1
  have h2a : s+t ≤ M := (le_abs_self _).trans h2
  have h2b : -(s+t) ≤ M := (neg_le_abs _).trans h2
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg hs, abs_of_nonneg ht]
    exact h2a
  · rw [abs_of_nonneg hs, abs_of_nonpos ht]
    linarith
  · rw [abs_of_nonpos hs, abs_of_nonneg ht]
    linarith
  · rw [abs_of_nonpos hs, abs_of_nonpos ht]
    linarith

theorem norm_bound_of_reflected_det (a b c d M : ℝ)
    (ha : (1/2 : ℝ) ≤ |a|) (hb : (1/2 : ℝ) ≤ |b|)
    (h1 : |a*d-b*c| ≤ M) (h2 : |a*d+b*c| ≤ M) :
    c^2+d^2 ≤ 4*M^2 := by
  have h := abs_sum_of_signed_bounds (a*d) (b*c) M h1 h2
  rw [abs_mul, abs_mul] at h
  have hc := mul_le_mul_of_nonneg_right ha (abs_nonneg d)
  have hd := mul_le_mul_of_nonneg_right hb (abs_nonneg c)
  have hs : |c|+|d| ≤ 2*M := by linarith
  have hm : 0 ≤ M := (abs_nonneg _).trans h1
  have hn : 0 ≤ 2*M+(|c|+|d|) := by positivity
  have hp := mul_nonneg (sub_nonneg.mpr hs) hn
  nlinarith [sq_abs c, sq_abs d, mul_nonneg (abs_nonneg c) (abs_nonneg d)]

theorem wrapped_example :
    norm 24 1 = 553 ∧ norm 217 9 = 45217 ∧
    det 24 1 217 9 = -1 ∧ det 24 1 208 (-9) = -424 ∧
    45217 ≤ 3*(det 24 1 208 (-9))^2 := by
  norm_num [norm, det]

end W32CorrelatedCell
