import Mathlib

namespace Fleet661

theorem diagonal_metric_collision_factor (A B x X y Y : ℤ)
    (h : A*x^2+B*y^2=A*X^2+B*Y^2) :
    A*(x-X)*(x+X)=B*(Y-y)*(Y+y) := by
  nlinarith only [h]

theorem diagonal_metric_reduced_product (A B u v s t : ℤ)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (h : A*(B*u*v)=B*(A*s*t)) : u*v=s*t := by
  have hh : (A*B)*(u*v-s*t)=0 := by
    calc
      (A*B)*(u*v-s*t) = A*(B*u*v)-B*(A*s*t) := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hh with hab | hd
  · exact ((mul_ne_zero hA hB) hab).elim
  · exact sub_eq_zero.mp hd

theorem diagonal_metric_difference_recovery (x X y Y a b c d : ℤ)
    (ha : a=x-X) (hb : b=x+X) (hc : c=Y-y) (hd : d=Y+y) :
    2*x=a+b ∧ 2*X=b-a ∧ 2*y=d-c ∧ 2*Y=d+c := by
  omega

theorem diagonal_metric_no_large_coefficient_collision (A B x X y Y R : ℤ)
    (hA : 0 < A) (hB : 0 < B) (hx : 0 ≤ X) (hxx : X < x)
    (hy : 0 ≤ y) (hyY : y < Y) (hYR : Y ≤ R)
    (h : A*x^2+B*y^2=A*X^2+B*Y^2)
    (hlarge : B*R^2 < A) : False := by
  have hgap : 1 ≤ x^2-X^2 := by
    have h1 : 1 ≤ x-X := by omega
    have h2 : 1 ≤ x+X := by omega
    have h3 : 0 ≤ (x-X-1)*(x+X-1) := mul_nonneg (by omega) (by omega)
    nlinarith only [h1,h2,h3]
  have hleft := mul_le_mul_of_nonneg_left hgap hA.le
  have hR : Y^2 ≤ R^2 := by
    have hh : 0 ≤ (R-Y)*(R+Y) := mul_nonneg (by omega) (by omega)
    nlinarith only [hh]
  have hright := mul_le_mul_of_nonneg_left hR hB.le
  have hypos : 0 ≤ B*y^2 := mul_nonneg hB.le (sq_nonneg y)
  nlinarith only [hleft,hright,hypos,h,hlarge]

theorem diagonal_metric_energy_lower (W K E C : ℝ)
    (hW : 0 < W) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hE : E ≤ W+C) (hCS : W^2 ≤ K*E) :
    W^2/(W+C) ≤ K := by
  apply (div_le_iff₀ (show 0 < W+C by linarith)).2
  exact hCS.trans (mul_le_mul_of_nonneg_left hE hK)

end Fleet661
