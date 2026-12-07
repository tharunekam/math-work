prelude
import Init.Data.Nat.Basic

namespace A087597.NatGap

private def quad (k a b c : Nat) : Nat := a * (k*k) + b*k + c

private theorem affine_product (k a b c d : Nat) :
    (a*k + b) * (c*k + d) = quad k (a*c) (a*d + b*c) (b*d) := by
  simp only [quad, Nat.mul_add, Nat.mul_comm,
    Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem scale_quad (k a b c s : Nat) :
    s * quad k a b c = quad k (s*a) (s*b) (s*c) := by
  simp only [quad, Nat.mul_add, Nat.mul_assoc]

private theorem product_mono {x y : Nat} (h : x ≤ y) :
    x * (x + 1) ≤ y * (y + 1) :=
  Nat.mul_le_mul h (Nat.add_le_add_right h 1)

/-- No integer index at least 17 can have a two-decimal-digit triangular
extension. Triangular values are doubled to avoid any division. -/
theorem exclude_from_17 (k m : Nat)
    (lo : 100 * ((k+17)*(k+18)) ≤ m*(m+1))
    (hi : m*(m+1) < 100 * ((k+17)*(k+18)) + 200) : False := by
  have base : 100 * ((k+17)*(k+18)) = quad k 100 3500 30600 := by
    have f := affine_product k 1 17 1 18
    simp only [Nat.one_mul] at f
    rw [f, scale_quad]
  have top : 100 * ((k+17)*(k+18)) + 200 = quad k 100 3500 30800 := by
    rw [base]
    exact Nat.add_assoc _ _ _
  rw [base] at lo
  rw [top] at hi
  have left : (10*k+174)*(10*k+175) = quad k 100 3490 30450 :=
    affine_product k 10 174 10 175
  have right : (10*k+175)*(10*k+176) = quad k 100 3510 30800 :=
    affine_product k 10 175 10 176
  cases Nat.lt_or_ge m (10*k+175) with
  | inl h =>
    have cut : m ≤ 10*k+174 := Nat.le_of_lt_succ h
    have hprod := product_mono cut
    change m*(m+1) ≤ (10*k+174)*(10*k+175) at hprod
    rw [left] at hprod
    have hcoeff := Nat.mul_le_mul_right k (show 3490 ≤ 3500 by decide)
    have hsum := Nat.add_le_add_left hcoeff (100*(k*k))
    have strict : quad k 100 3490 30450 < quad k 100 3500 30600 :=
      Nat.add_le_add hsum (show 30451 ≤ 30600 by decide)
    exact (Nat.not_lt_of_ge (Nat.le_trans lo hprod)) strict
  | inr h =>
    have cut : 10*k+175 ≤ m := h
    have hprod := product_mono cut
    change (10*k+175)*(10*k+176) ≤ m*(m+1) at hprod
    rw [right] at hprod
    have hcoeff := Nat.mul_le_mul_right k (show 3500 ≤ 3510 by decide)
    have hsum := Nat.add_le_add_left hcoeff (100*(k*k))
    have upper : quad k 100 3500 30800 ≤ quad k 100 3510 30800 :=
      Nat.add_le_add_right hsum 30800
    exact (Nat.not_lt_of_ge (Nat.le_trans upper hprod)) hi

/-- Sharp two-digit bound, phrased directly for the parent triangular index. -/
theorem two_digit_index_bound (n m : Nat)
    (lo : 100 * (n*(n+1)) ≤ m*(m+1))
    (hi : m*(m+1) < 100 * (n*(n+1)) + 200) : n ≤ 16 := by
  cases Nat.lt_or_ge n 17 with
  | inl h => exact Nat.le_of_lt_succ h
  | inr h =>
    cases Nat.le.dest h with
    | intro k hk =>
      have hn : n = k + 17 := Eq.trans (Eq.symm hk) (Nat.add_comm 17 k)
      rw [hn] at lo hi
      exact False.elim (exclude_from_17 k m lo hi)

#print axioms exclude_from_17
#print axioms two_digit_index_bound
end A087597.NatGap

