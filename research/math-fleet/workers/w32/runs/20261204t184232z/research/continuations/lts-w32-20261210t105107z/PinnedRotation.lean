namespace Fleet661

/-- Once one nonzero residue coordinate agrees, equal products force the other. -/
theorem pinnedRotation_other_residue {K : Type*} [Field K] (a b c d : K)
    (ha : a ≠ 0) (hac : a = c) (h : a*b = c*d) : b=d := by
  subst c
  have hh : a*(b-d)=0 := by
    rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha)

/-- A nonzero integral difference in a scalar sublattice has squared norm
at least the square of its scalar modulus. -/
theorem pinnedRotation_scalar_lower (C x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) :
    C^2 ≤ (C*x)^2+(C*y)^2 := by
  have hxy : 1 ≤ x^2+y^2 := by
    rcases h with hx | hy
    · have hx' : 1 ≤ x^2 := by
        rcases lt_or_gt_of_ne hx with hn | hp
        · have : x ≤ -1 := by omega
          nlinarith [sq_nonneg (x+1)]
        · have : 1 ≤ x := by omega
          nlinarith [sq_nonneg (x-1)]
      nlinarith [sq_nonneg y]
    · have hy' : 1 ≤ y^2 := by
        rcases lt_or_gt_of_ne hy with hn | hp
        · have : y ≤ -1 := by omega
          nlinarith [sq_nonneg (y+1)]
        · have : 1 ≤ y := by omega
          nlinarith [sq_nonneg (y-1)]
      nlinarith [sq_nonneg x]
  calc
    C^2 = C^2*1 := by ring
    _ ≤ C^2*(x^2+y^2) := mul_le_mul_of_nonneg_left hxy (sq_nonneg C)
    _ = (C*x)^2+(C*y)^2 := by ring

/-- Equal norms bound the squared difference by four times the norm. -/
theorem pinnedRotation_difference_upper (a b c d D : ℤ)
    (hu : a^2+b^2=D) (hv : c^2+d^2=D) :
    (a-c)^2+(b-d)^2 ≤ 4*D := by
  nlinarith [sq_nonneg (a+c), sq_nonneg (b+d)]

/-- Eliminate the reduced denominator from the shared-pin budget. -/
theorem pinnedRotation_budget (C C0 D L X : ℤ)
    (hC0 : 0 ≤ C0) (hD : C^2 ≤ 4*D)
    (hL : C0*D ≤ L) (hX : L ≤ 4*X) : C0*C^2 ≤ 16*X := by
  have hh := mul_le_mul_of_nonneg_left hD hC0
  nlinarith

/-- The Gaussian products of g with 1+iT and 1-iT have identical norms. -/
theorem pinnedRotation_conjugate_products (a b T : ℤ) :
    (a-b*T)^2+(b+a*T)^2 = (a+b*T)^2+(b-a*T)^2 := by ring

end Fleet661
