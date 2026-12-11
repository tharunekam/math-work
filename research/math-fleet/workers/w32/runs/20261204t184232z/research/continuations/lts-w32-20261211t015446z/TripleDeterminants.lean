
namespace Fleet661

/-- A nonzero dot product makes the determinant-norm inequality strict. -/
theorem tripleDet_norm_strict (a b c d : ℝ) (hd : a*c+b*d≠0) :
    (a*d-b*c)^2<(a^2+b^2)*(c^2+d^2) := by
  have h : (a*d-b*c)^2+(a*c+b*d)^2=(a^2+b^2)*(c^2+d^2) := by ring
  have hp : 0<(a*c+b*d)^2 := sq_pos_of_ne_zero hd
  nlinarith only [h,hp]

/-- A nonzero divisor multiple inherits the strict determinant budget. -/
theorem tripleDet_divisor_cost (m k d B C : ℝ)
    (he : d=m*k) (hk : 1≤k^2) (hs : d^2<B*C) : m^2<B*C := by
  rw [he] at hs
  have h := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hk)
  nlinarith only [h,hs]

/-- Multiply three strict matching determinant budgets and cancel their common weight. -/
theorem tripleDet_weight_product (A B C D BU CU DU Z : ℝ)
    (hA : 0<A) (hB : 0<B) (hC : 0<C) (hD : 0<D)
    (hBU : 0<BU) (hCU : 0<CU) (hDU : 0<DU) (hZ : 0<Z)
    (hp : B*C*D=BU*CU*DU*Z)
    (h1 : (A*BU)^2<C*D) (h2 : (A*CU)^2<B*D)
    (h3 : (A*DU)^2<B*C) : A^3<Z := by
  have hCU2 : 0<(A*CU)^2 := sq_pos_of_ne_zero (ne_of_gt (mul_pos hA hCU))
  have hDU2 : 0<(A*DU)^2 := sq_pos_of_ne_zero (ne_of_gt (mul_pos hA hDU))
  have hCD : 0<C*D := mul_pos hC hD
  have hBD : 0<B*D := mul_pos hB hD
  have h12 : (A*BU)^2*(A*CU)^2<(C*D)*(B*D) := by
    calc
      (A*BU)^2*(A*CU)^2<(C*D)*(A*CU)^2 := mul_lt_mul_of_pos_right h1 hCU2
      _ < (C*D)*(B*D) := mul_lt_mul_of_pos_left h2 hCD
  have h123 : (A*BU)^2*(A*CU)^2*(A*DU)^2<(C*D)*(B*D)*(B*C) := by
    calc
      (A*BU)^2*(A*CU)^2*(A*DU)^2<(C*D)*(B*D)*(A*DU)^2 :=
        mul_lt_mul_of_pos_right h12 hDU2
      _ < (C*D)*(B*D)*(B*C) := mul_lt_mul_of_pos_left h3 (mul_pos hCD hBD)
  have hh : (A^3*(BU*CU*DU))^2<((BU*CU*DU)*Z)^2 := by
    calc
      (A^3*(BU*CU*DU))^2=(A*BU)^2*(A*CU)^2*(A*DU)^2 := by ring
      _ < (C*D)*(B*D)*(B*C) := h123
      _ = (B*C*D)^2 := by ring
      _ = _ := by rw [hp]
  have hpos : 0<BU*CU*DU := mul_pos (mul_pos hBU hCU) hDU
  have hl : A^3*(BU*CU*DU)<(BU*CU*DU)*Z := by
    by_contra! hle
    have hp1 : 0≤(BU*CU*DU)*Z := (mul_pos hpos hZ).le
    have hp2 : 0≤A^3*(BU*CU*DU) := le_trans hp1 hle
    have hs := mul_le_mul hle hle hp1 hp2
    exact (not_lt_of_ge (by simpa only [pow_two] using hs)) hh
  by_contra! hle
  have hm := mul_le_mul_of_nonneg_right hle hpos.le
  rw [mul_comm Z (BU*CU*DU)] at hm
  exact (not_lt_of_ge hm) hl

end Fleet661
